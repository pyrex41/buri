"""Print resumable L3 statement assignments. This never evaluates proof evidence."""
import argparse
import hashlib
import json
from graphlib import CycleError, TopologicalSorter
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
DRAFT_PARTS = {'Header.sml', 'Contracts.sml', 'Projection.sml'}


def draft_path(task_id, part, root=ROOT):
    if (not isinstance(task_id, str) or not task_id.replace('-', '').isalnum()
            or not isinstance(part, str) or part not in DRAFT_PARTS
            or '/' in part or '\\' in part):
        raise ValueError('invalid draft path')
    path = root / 'migration' / 'l3-drafts' / task_id / part
    if not path.resolve().is_relative_to(root.resolve()):
        raise ValueError('draft path escapes repository: '+str(path))
    return path


def validate_shards(shards, terms):
    labels = [line.split(b'\t', 1)[0].decode() for line in terms.splitlines()]
    assigned, seen = [], set()
    for shard in shards:
        key = shard['id']
        if (not key.isascii() or not key.replace('-', '').isalnum() or key in seen
                or not shard['goals'] or shard['state'] != 'UNKNOWN'
                or not set(shard['after']) <= seen):
            raise ValueError('invalid proof shard or dependency order')
        seen.add(key)
        assigned.extend(shard['goals'])
    if not labels or len(set(labels)) != len(labels) or sorted(assigned) != sorted(labels):
        raise ValueError('proof shards must partition the reviewed labels')


def validate_draft_dependencies(task_rows, root=ROOT):
    tasks = {task['id']: task for task in task_rows}
    if len(tasks) != len(task_rows):
        raise ValueError('duplicate task')
    graph = TopologicalSorter()
    for name, task in tasks.items():
        if (not isinstance(name, str) or not name.replace('-', '').isalnum()
                or not isinstance(task.get('after', []), list)):
            raise ValueError('invalid task dependency path '+str(name))
        own_draft = task.get('draft', {})
        if not isinstance(own_draft, dict):
            raise ValueError('invalid draft declaration for '+name)
        for part, digest in own_draft.items():
            if not isinstance(digest, str) or len(digest) != 64:
                raise ValueError('invalid draft digest for '+name)
            path = draft_path(name, part, root)
            try:
                actual = hashlib.sha256(path.read_bytes()).hexdigest()
            except OSError as exc:
                raise ValueError('missing draft file '+str(path.relative_to(root))) from exc
            if actual != digest:
                raise ValueError('changed statement draft '+str(path.relative_to(root)))

        if 'typed_snapshot' in task:
            snapshot = task['typed_snapshot']
            if (not own_draft or snapshot.get('sources') != own_draft
                    or snapshot.get('stage') != 'pre_proof' or not snapshot.get('reviewer')):
                raise ValueError('stale typed snapshot for '+name)
            path = draft_path(name, 'Contracts.sml', root).with_name('typed.tsv')
            if path.is_symlink() or not path.is_file():
                raise ValueError('missing typed snapshot for '+name)
            terms = path.read_bytes()
            labels = [line.split(b'\t', 1)[0].decode() for line in terms.splitlines()]
            if (not labels or labels != snapshot.get('labels') or len(labels) != len(set(labels))
                    or hashlib.sha256(terms).hexdigest() != snapshot.get('terms_sha256')):
                raise ValueError('changed typed snapshot for '+name)

        if 'statement_review' in task:
            review = task['statement_review']
            if (not isinstance(review, dict) or review.get('stage') != 'pre_proof'
                    or not review.get('reviewer') or not own_draft
                    or review.get('sources') != own_draft):
                raise ValueError('stale statement review for '+name)
            path = draft_path(name, 'Contracts.sml', root).with_name('reviewed.tsv')
            if path.is_symlink() or not path.is_file():
                raise ValueError('missing reviewed terms for '+name)
            terms = path.read_bytes()
            if (hashlib.sha256(terms).hexdigest() != review.get('terms_sha256')
                    or not terms or len(terms.splitlines()) != review.get('goals')):
                raise ValueError('changed reviewed terms for '+name)

        if 'proof_shards' in task:
            if 'statement_review' not in task:
                raise ValueError('proof shards require reviewed statements')
            validate_shards(task['proof_shards'], terms)
        dependencies = task.get('draft_dependencies', {})
        if not isinstance(dependencies, dict):
            raise ValueError('invalid draft dependencies for '+name)
        for dep_id, declaration in dependencies.items():
            if dep_id not in tasks or dep_id == name:
                raise ValueError('unknown or self draft dependency '+str(dep_id))
            if (not isinstance(declaration, dict)
                    or declaration.get('kind') != 'reviewed_statement_draft_only'
                    or not isinstance(declaration.get('files'), dict)):
                raise ValueError('invalid draft dependency declaration '+dep_id)
            files = declaration['files']
            for part in files:
                draft_path(dep_id, part, root)
            source_draft = tasks[dep_id].get('draft', {})
            if not files or set(files) != set(source_draft) or files != source_draft:
                raise ValueError('incomplete or unbound draft dependency '+dep_id)
            for part, digest in files.items():
                path = draft_path(dep_id, part, root)
                try:
                    actual = hashlib.sha256(path.read_bytes()).hexdigest()
                except OSError as exc:
                    raise ValueError('missing draft dependency '+str(path.relative_to(root))) from exc
                if actual != digest:
                    raise ValueError('changed draft dependency '+str(path.relative_to(root)))
        graph.add(name, *task.get('after', []), *dependencies.keys())
    try:
        list(graph.static_order())
    except CycleError as exc:
        raise ValueError('cyclic task or draft dependency') from exc


GUARD_PROJECTIONS = {
    'vm-root-allocator-guard': ('__libc_realloc', (
        ('allocatorGuardPrefixBytes021', 0x4e1f6, 0x4e216),
        ('allocatorNullDelegateBytes021', 0x4e228, 0x4e232))),
    'vm-root-malloc-prefix': ('__libc_malloc_impl', (
        ('allocatorMallocPrefixBytes021', 0x4d64e, 0x4d668),)),
}


def validate_guard_bytes(raw, contracts, task_id):
    """Compare draft literal lists to the locked symbol before distributing it."""
    symbol_name, ranges = GUARD_PROJECTIONS[task_id]
    validate_byte_ranges(raw, contracts, symbol_name, ranges)


def validate_size_bytes(allocator, errno, header):
    for raw, symbol, name, start, size in (
            (allocator, '__libc_realloc', 'allocatorReallocBodyBytes021', 0x4e1f6, 896),
            (allocator, '__libc_malloc_impl', 'allocatorMallocBodyBytes021', 0x4d64e, 734),
            (errno, '__errno_location', 'allocatorSizeErrnoHelperBytes021', 0x4caa6, 8)):
        validate_byte_ranges(raw, header, symbol, [(name, start, start + size)])


def validate_byte_ranges(raw, contracts, symbol_name, ranges):
    symbol, = [s for s in json.loads(raw)['symbols'] if s['name'] == symbol_name]
    data = bytes.fromhex(symbol['data'])
    start = symbol['address']
    for name, lo, hi in ranges:
        if not start <= lo < hi <= start + len(data):
            raise ValueError('allocator guard outside symbol')
        pairs = ';'.join(f'(0x{pc:x}w,0x{data[pc-start]:02x}w)' for pc in range(lo, hi))
        marker = f'Definition {name}_def:'
        body = contracts.partition(marker)[2].partition('\nEnd')
        expected = f'{name}:(word64#word8)list=[{pairs}]'
        if contracts.count(marker) != 1 or not body[1] or ''.join(body[0].split()) != expected:
            raise ValueError('allocator byte projection drift in ' + name)


def validate_allocator_artifact(raw, expected_digest, lock, release):
    expected = {
        'realloc': (0x4e1ee, 8),
        '__libc_realloc': (0x4e1f6, 896),
        '__libc_malloc_impl': (0x4d64e, 734),
    }
    validate_symbols(raw, expected_digest, lock, release, expected)


def validate_errno_artifact(raw, expected_digest, lock, release):
    validate_symbols(raw, expected_digest, lock, release, {'__errno_location': (0x4caa6, 8)})
    if json.loads(raw)['symbols'][0]['data'] != '12851305c5f58280':
        raise ValueError('errno helper bytes drift')


def validate_symbols(raw, expected_digest, lock, release, expected):
    if hashlib.sha256(raw).hexdigest() != expected_digest:
        raise ValueError('changed allocator bytes')
    artifact = json.loads(raw)
    if (artifact.get('kind') != 'elf_symbol_bytes'
            or artifact.get('execution') != 'UNKNOWN'
            or artifact.get('release') != 'v0.21'
            or artifact.get('revision') != release
            or release != lock['commit']
            or artifact.get('binary_sha256') != lock['binary_sha256']):
        raise ValueError('unbound allocator symbol bytes')
    rows = artifact.get('symbols')
    if not isinstance(rows, list) or [row.get('name') for row in rows if isinstance(row, dict)] != list(expected):
        raise ValueError('allocator symbol set or order drift')
    for row in rows:
        name = row['name']
        address, size = expected[name]
        try:
            data = bytes.fromhex(row['data'])
        except (KeyError, TypeError, ValueError) as exc:
            raise ValueError('invalid allocator symbol bytes '+name) from exc
        mapping = row.get('load_mapping')
        numeric_mapping = ('offset', 'vaddr', 'filesz', 'memsz', 'flags')
        if (type(row.get('address')) is not int or row['address'] != address
                or type(row.get('size')) is not int or row['size'] != size
                or type(row.get('file_offset')) is not int or row['file_offset'] < 0
                or len(data) != size
                or hashlib.sha256(data).hexdigest() != row.get('data_sha256')
                or not isinstance(mapping, dict)
                or any(type(mapping.get(key)) is not int for key in numeric_mapping)
                or mapping.get('offset') != 0 or mapping.get('vaddr') != 0x10000
                or mapping.get('filesz') != 337648 or mapping.get('memsz') != 67461120
                or mapping.get('flags') != 7
                or row['file_offset'] != mapping['offset'] + address - mapping['vaddr']):
            raise ValueError('allocator symbol metadata or load mapping drift '+name)
    return artifact


CANDIDATE_TASKS = set(GUARD_PROJECTIONS) | {'vm-root-growth-guard'}
REGISTERED_GOAL_THEORIES = {
    'AllocatorGuard021': 'L3AllocatorGuard021',
    'AllocatorMallocPrefix021': 'L3MallocPrefix021',
    'RootGrowthGuard021': 'L3RootGrowthGuard021',
}


def candidate_inputs(records, tasks, read, manifest=None):
    """Check packaging provenance and coverage only. HOL4 checks conclusions."""
    if set(records) != CANDIDATE_TASKS:
        raise ValueError('wrong allocator candidate set')
    reviews = {t['id']: t.get('statement_review') for t in tasks}
    task_by_id = {t['id']: t for t in tasks}
    pins = {}
    for name, record in records.items():
        review = reviews.get(name)
        if not review or record.get('reviewer') != review['reviewer']:
            raise ValueError('missing or stale allocator review '+name)
        base = 'migration/l3-drafts/'+name+'/'
        terms = base+'reviewed.tsv'
        proof = 'hol4/allocator/'+name+'/Proof.sml'
        if set(review['sources']) != {'Header.sml', 'Contracts.sml'}:
            raise ValueError('wrong allocator review sources '+name)
        required = {base+part: digest for part, digest in review['sources'].items()}
        required[terms] = review['terms_sha256']
        inputs = record['inputs']
        proofs = {proof}
        if name in GUARD_PROJECTIONS:
            proofs.add('hol4/allocator/StoreOrder.sml')
        if name == 'vm-root-allocator-guard':
            proofs.add('hol4/allocator/vm-root-allocator-guard/SavedOrder.sml')
        if set(inputs) != set(required) | proofs or any(
                inputs[path] != digest for path, digest in required.items()):
            raise ValueError('wrong allocator candidate inputs '+name)
        for path, digest in inputs.items():
            if (ROOT/path).resolve() != ROOT/path or hashlib.sha256(read(path)).hexdigest() != digest:
                raise ValueError('changed allocator candidate '+path)
        labels = [line.split(b'\t', 1)[0].decode().rsplit('.', 1)[-1]
                  for line in read(terms).splitlines()]
        declared = record['expected'] + record['pending']
        if len(set(labels)) != len(labels) or sorted(declared) != sorted(labels):
            raise ValueError('incomplete or duplicate allocator goals '+name)
        if manifest is not None:
            reviewed = [line.split(b'\t', 1)[0].decode() for line in read(terms).splitlines()]
            registered = []
            for label in reviewed:
                theory, sep, theorem = label.partition('.')
                mapped = REGISTERED_GOAL_THEORIES.get(theory)
                if not sep or not mapped:
                    raise ValueError('unregistered allocator goal '+label)
                registered.append(mapped+'.'+theorem)
            if (len(set(registered)) != len(registered)
                    or any(label not in manifest['goals'] for label in registered)):
                raise ValueError('unregistered allocator goal '+name)
            declared_theorems = task_by_id[name].get('theorems')
            if task_by_id[name].get('state') in ('local_counterexample', 'local_conditional') and (
                    not isinstance(declared_theorems, list)
                    or sorted(declared_theorems) != sorted(registered)):
                raise ValueError('allocator theorem inventory mismatch '+name)
        pins.update(inputs)
    return pins


def inventory():
    data = ROOT / 'migration'
    queue = json.loads((data / 'l3-queue.json').read_bytes())
    manifest = json.loads((data / 'l3-021.json').read_bytes())
    installed = json.loads((data / 'installed-021.json').read_bytes())
    if (queue['release'] != installed['revision'] or queue['source_kind'] != 'empirical'
            or queue["proof_authority"] != "HOL4"
            or queue["review_gate"] != "docs/shen-jit/scoped-proofs.md" or not (ROOT / queue['review_gate']).is_file()):
        raise ValueError('release, review or evidence boundary drift')
    if 'migration/allocator-candidates.json' not in manifest['inputs']:
        raise ValueError('missing allocator candidate index pin')
    for group in (manifest, installed):
        for name, expected in group['inputs'].items():
            path = Path(name)
            if (path.is_absolute() or '..' in path.parts or '\\' in name
                    or path.parts[0] not in ('scripts', 'migration', 'hol4', 'ports')
                    or (ROOT/path).resolve() != ROOT/path):
                raise ValueError('invalid source path '+name)
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
                raise ValueError('changed replay input '+name)
    if (queue['source'] != 'migration/rv64-slow.tsv'
            or queue['primitive_source'] != 'migration/rv64-primitive.tsv'
            or not {queue['source'], queue['primitive_source']} <= installed['inputs'].keys()):
        raise ValueError('unbound sample source')
    validate_draft_dependencies(queue['tasks'])
    size = next(t for t in queue['tasks'] if t['id'] == 'vm-root-allocator-size')
    index = 'migration/allocator-size-candidates.json'
    packet = json.loads((ROOT/index).read_bytes())
    review = size['statement_review']
    draft = 'migration/l3-drafts/vm-root-allocator-size/'
    pins = {draft+k: v for k, v in review['sources'].items()}
    pins[draft+'reviewed.tsv'] = review['terms_sha256']
    pins['migration/rv64-errno.json'] = queue['errno_bytes_sha256']
    for part in ('Arithmetic', 'Compare', 'Witness', 'RequestBridge', 'CodeFrame', 'ErrnoStore', 'Restore', 'Readback', 'ErrnoCall', 'ErrnoMoves', 'Suffix', 'Rejection', 'HeaderReads'):
        proof = 'hol4/allocator/vm-root-allocator-size/'+part+'.sml'
        pins[proof] = hashlib.sha256((ROOT/proof).read_bytes()).hexdigest()
    names = packet['expected'] + packet['pending']
    labels = [label for shard in size['proof_shards'] for label in shard['goals']]
    if (index not in manifest['inputs'] or packet['inputs'] != pins
            or packet['reviewer'] != review['reviewer']
            or sorted('AllocatorSize021.'+n for n in names) != sorted(labels)):
        raise ValueError('allocator size proof inputs or goals drift')
    candidate_inputs(json.loads((data/'allocator-candidates.json').read_bytes()),
                     queue['tasks'], lambda path: (ROOT/path).read_bytes(), manifest)
    if not set(queue['prerequisites']) <= manifest['goals'].keys():
        raise ValueError('unknown prerequisite')
    raw = (data / 'rv64-call-bytes.json').read_bytes()
    artifact = json.loads(raw)
    lock = json.loads((ROOT / 'ports/shen-jit/v021.lock.json').read_bytes())
    if (hashlib.sha256(raw).hexdigest() != queue['elf_bytes_sha256']
            or artifact['revision'] != queue['release']
            or artifact['binary_sha256'] != lock['binary_sha256']
            or artifact['kind'] != 'elf_bytes' or artifact['execution'] != 'UNKNOWN'):
        raise ValueError('unbound ELF byte extraction')
    raw = (data / 'rv64-primitives.json').read_bytes()
    table = json.loads(raw)
    if (hashlib.sha256(raw).hexdigest() != queue['primitive_table_sha256']
            or table['revision'] != queue['release']
            or table['executable'] != lock['binary_sha256']
            or table['kind'] != 'static_ELF_observation' or table['proof'] != 'UNKNOWN'):
        raise ValueError('unbound primitive table')
    allocator_raw = (data/'rv64-allocator.json').read_bytes()
    validate_allocator_artifact(allocator_raw, queue['allocator_bytes_sha256'],
                                lock, queue['release'])
    validate_errno_artifact((data/'rv64-errno.json').read_bytes(), queue['errno_bytes_sha256'],
                            lock, queue['release'])
    for task in queue['tasks']:
        if task['id'] == 'vm-root-allocator-size' and 'draft' in task:
            validate_size_bytes(allocator_raw, (data/'rv64-errno.json').read_bytes(),
                                draft_path(task['id'], 'Header.sml').read_text())
        if task['id'] in GUARD_PROJECTIONS:
            validate_guard_bytes(allocator_raw, draft_path(task['id'], 'Contracts.sml').read_text(), task['id'])
    for name, symbol, address, size in (('raise', 'raise_with', 0x1c500, 278),
                                        ('root', 'vm_root', 0x110c0, 148)):
        raw = (data / f'rv64-{name}.json').read_bytes()
        fn = json.loads(raw)
        if (hashlib.sha256(raw).hexdigest() != queue[name+'_bytes_sha256']
                or fn['revision'] != queue['release'] or fn['binary_sha256'] != lock['binary_sha256']
                or fn['kind'] != 'elf_bytes' or fn['execution'] != 'UNKNOWN'
                or fn['symbol'] != symbol or fn['address'] != hex(address)
                or fn['size'] != size or len(bytes.fromhex(fn['data'])) != size):
            raise ValueError('unbound '+symbol+' projection')
    return queue, manifest


def assignments(queue, manifest):
    tasks = {t['id']: t for t in queue['tasks']}
    if len(tasks) != len(queue['tasks']):
        raise ValueError('duplicate task')
    validate_draft_dependencies(queue['tasks'])
    graph = TopologicalSorter()
    for name, task in tasks.items():
        if not set(task['after']) <= tasks.keys():
            raise ValueError('unknown dependency for '+name)
        graph.add(name, *task['after'])
    available = set()
    try:
        order = graph.static_order()
    except CycleError as exc:
        raise ValueError('cyclic task or draft dependency') from exc
    for name in order:
        task = tasks[name]
        waiting = sorted(set(task['after']) - available)
        if task['state'] in ('local_counterexample', 'local_conditional'):
            theorem_names = task.get('theorems', [task.get('theorem')])
            if (waiting or not theorem_names
                    or any(theorem not in manifest['goals'] for theorem in theorem_names)
                    or task['replay'] != 'make hol-l3-021'):
                raise ValueError('unbound local result '+name)
            available.add(name)
        elif task['state'] != 'UNKNOWN':
            raise ValueError('unrecognized scheduling state '+name)
        yield {**task, 'waiting_for': waiting,
               'ready_for_statement': not waiting and name not in available}



def packet(name, rows, queue, manifest, output, *, snapshot=None, shard_id=None):
    """Export a deterministic source packet. No agent response is loaded here."""
    validate_draft_dependencies(queue['tasks'])
    task = next((r for r in rows if r['id'] == name), None)
    if not task or not task['ready_for_statement']:
        raise ValueError('not ready for statement drafting: '+name)
    # A wave shares one immutable copy of each input and executable bit.
    # Never cache across independent exports. Each packet still checks its pins.
    if snapshot is None:
        snapshot = {}

    def source(path):
        if path not in snapshot:
            file = ROOT/path
            snapshot[path] = (file.read_bytes(), bool(file.stat().st_mode & 0o111))
        return snapshot[path]

    if json.loads(source('migration/l3-queue.json')[0]) != queue:
        raise ValueError('queue changed during packaging')
    if json.loads(source('migration/l3-021.json')[0]) != manifest:
        raise ValueError('manifest changed during packaging')
    original = next((t for t in queue['tasks'] if t['id'] == name), None)
    if not original or any(task.get(k) != v for k, v in original.items()) or (
            task.get('statement_review') != original.get('statement_review')):
        raise ValueError('stale assignment '+name)
    installed = json.loads(source('migration/installed-021.json')[0])
    paths = set(manifest['inputs']) | set(installed['inputs']) | {
        'tests/shen-jit/entry-v021.shen',
        'scripts/rv64-raise.py', 'migration/rv64-raise.json', 'migration/rv64-root.json',
        'scripts/rv64-call-bytes.py', 'migration/rv64-call-bytes.json',
        'scripts/rv64-allocator.py', 'tests/rv64_allocator.py', 'scripts/compare-l3-terms.py',
        'migration/rv64-allocator.json', 'tests/l3_preflight.py',
        'scripts/bootstrap-hol4', 'scripts/bootstrap', 'flake.lock', 'flake.nix',
        'toolchain.lock.json', 'rocq-packages.lock', 'Makefile', 'scripts/l3-work.py',
        'migration/l3-021.json', 'migration/l3-queue.json', 'migration/ISA.md',
        'docs/shen-jit/dispatch.md', 'docs/BUILD.md', queue['review_gate'], 'AGENTS.md',
    }
    if name in ('vm-root-fast', 'overflow-root-handoff'):
        index = 'migration/fast-candidates.json'
        raw = source(index)[0]
        if hashlib.sha256(raw).hexdigest() != manifest['inputs'].get(index):
            raise ValueError('changed fast candidate index')
        packet = json.loads(raw)
        fast = next(t for t in queue['tasks'] if t['id'] == 'vm-root-fast')
        pins = {'migration/l3-drafts/vm-root-fast/'+k: v for k,v in fast['draft'].items()}
        pins['migration/l3-drafts/vm-root-fast/typed.tsv'] = fast['typed_snapshot']['terms_sha256']
        for path in ('hol4/fast/Branch.sml','hol4/fast/Witness.sml'):
            pins[path] = hashlib.sha256(source(path)[0]).hexdigest()
        names = packet['expected'] + packet['pending']
        if (packet['inputs'] != pins or sorted('L3VMRootFast021.'+n for n in names)
                != sorted(fast['typed_snapshot']['labels'])):
            raise ValueError('changed fast candidate inputs or goals')
        paths.update(pins)
    candidates = {}
    if name in CANDIDATE_TASKS:
        index = 'migration/allocator-candidates.json'
        raw = source(index)[0]
        if hashlib.sha256(raw).hexdigest() != manifest['inputs'].get(index):
            raise ValueError('changed candidate index')
        candidates = candidate_inputs(json.loads(raw), queue['tasks'], lambda path: source(path)[0], manifest)
        paths.update(candidates)
    if task['state'] != 'UNKNOWN':
        raise ValueError('completed task has no draft packet: '+name)
    # Include source drafts for review only. They never enter the replay manifest.
    drafts = {}
    for part, digest in task.get('draft', {}).items():
        draft_path(name, part)
        drafts['migration/l3-drafts/'+name+'/'+part] = digest
    if 'statement_review' in task:
        drafts['migration/l3-drafts/'+name+'/reviewed.tsv'] = task['statement_review']['terms_sha256']
    if 'typed_snapshot' in task:
        drafts['migration/l3-drafts/'+name+'/typed.tsv'] = task['typed_snapshot']['terms_sha256']
    draft_dependencies = {}
    for dep_id, declaration in task.get('draft_dependencies', {}).items():
        recorded = {}
        for part, digest in sorted(declaration['files'].items()):
            path = draft_path(dep_id, part)
            relative = path.relative_to(ROOT).as_posix()
            drafts[relative] = digest
            recorded[relative] = digest
        dependency = next(t for t in queue['tasks'] if t['id'] == dep_id)
        if 'typed_snapshot' in dependency:
            relative = 'migration/l3-drafts/'+dep_id+'/typed.tsv'
            drafts[relative] = recorded[relative] = dependency['typed_snapshot']['terms_sha256']
        draft_dependencies[dep_id] = {
            'kind': declaration['kind'], 'files': recorded,
        }
    if name in ('vm-root-allocator-size', 'vm-root-allocator-effects'):
        paths.add('migration/rv64-errno.json')
    index = 'migration/allocator-size-candidates.json'
    raw = source(index)[0]
    if hashlib.sha256(raw).hexdigest() != manifest['inputs'].get(index):
        raise ValueError('changed size candidate index')
    size_pins = json.loads(raw)['inputs']
    paths.update(size_pins)
    if name == 'vm-root-allocator-size':
        # The size preflight checks the entire dependency queue offline.
        for item in queue['tasks']:
            directory = 'migration/l3-drafts/'+item['id']+'/'
            for part, pin in item.get('draft', {}).items():
                drafts[directory+part] = pin
            for field, part in [('typed_snapshot', 'typed.tsv'), ('statement_review', 'reviewed.tsv')]:
                if field in item:
                    drafts[directory+part] = item[field]['terms_sha256']
    paths.update(drafts)
    paths.add('migration/rv64-primitives.json')
    if name == 'run-arity-connection':
        paths.update({'scripts/rv64-primitives.py', 'rocq/JitBytecode.v'})
    files = {path: source(path)[0] for path in sorted(paths)}
    if sum(map(len, files.values())) > 16 * 1024 * 1024:
        raise ValueError('oversized packet')
    hashes = {path: hashlib.sha256(data).hexdigest() for path, data in files.items()}
    for group in (manifest, installed):
        if any(hashes[k] != v for k, v in group['inputs'].items()):
            raise ValueError('changed input while packaging')
    if any(hashes[path] != pin for path, pin in size_pins.items()):
        raise ValueError('changed size replay input while packaging')
    if any(hashes[path] != pin for path, pin in candidates.items()):
        raise ValueError('changed allocator candidate while packaging')
    if any(hashes[path] != digest for path, digest in drafts.items()):
        raise ValueError('changed statement draft while packaging')
    if hashes['migration/rv64-call-bytes.json'] != queue['elf_bytes_sha256']:
        raise ValueError('changed ELF extraction while packaging')
    table = 'migration/rv64-primitives.json'
    if hashes[table] != queue['primitive_table_sha256']:
        raise ValueError('changed primitive table while packaging')
    if name == 'run-arity-connection' and hashes['rocq/JitBytecode.v'] != json.loads(files[table])['historical_source']:
        raise ValueError('changed historical source while packaging')
    if hashes['migration/rv64-raise.json'] != queue['raise_bytes_sha256']:
        raise ValueError('changed raise_with bytes while packaging')
    if hashes['migration/rv64-root.json'] != queue['root_bytes_sha256']:
        raise ValueError('changed vm_root bytes while packaging')
    validate_allocator_artifact(files['migration/rv64-allocator.json'],
                                queue['allocator_bytes_sha256'],
                                json.loads(files['ports/shen-jit/v021.lock.json']), queue['release'])
    if 'migration/rv64-errno.json' in files:
        validate_errno_artifact(files['migration/rv64-errno.json'], queue['errno_bytes_sha256'],
                                json.loads(files['ports/shen-jit/v021.lock.json']), queue['release'])
    trace = json.loads(files['migration/rv64-entry.json'])
    if hashes['tests/shen-jit/entry-v021.shen'] != trace['fixture_sha256']:
        raise ValueError('changed capture fixture while packaging')
    assignment = dict(task=task, release=queue['release'], evidence='statement_draft_only',
                      workers=queue['workers'], gate=queue['review_gate'], replay='make hol-l3-021',
                      prerequisites=queue['prerequisites'],
                      draft_dependencies=draft_dependencies, inputs=hashes)
    if name in ('vm-root-fast', 'overflow-root-handoff'):
        assignment['candidate_replay'] = 'make hol-fast-candidates'
        assignment['candidate_tasks'] = ['vm-root-fast']
    elif name == 'vm-root-allocator-size':
        assignment['candidate_replay'] = 'make hol-size-candidates'
        assignment['candidate_tasks'] = [name]
    elif name in CANDIDATE_TASKS:
        growth = name == 'vm-root-growth-guard'
        assignment['candidate_replay'] = ('make hol-growth-candidates' if growth
                                          else 'make hol-allocator-candidates')
        assignment['candidate_tasks'] = sorted(CANDIDATE_TASKS if growth else GUARD_PROJECTIONS)
    if shard_id is not None:
        shard, = [item for item in original['proof_shards'] if item['id'] == shard_id]
        assignment['proof_shard'] = shard
        assignment['evidence'] = 'reviewed_statement_only'
        assignment['replay_scope'] = 'registered_prerequisites_only'
    files['assignment.json'] = (json.dumps(assignment, sort_keys=True, indent=2)+'\n').encode()
    with ZipFile(output, 'x', compression=ZIP_DEFLATED) as archive:
        for path, data in files.items():
            info = ZipInfo(path)
            info.create_system = 3
            executable = path != 'assignment.json' and source(path)[1]
            info.external_attr = (0o100755 if executable else 0o100644) << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED)


def proof_wave(name, directory, rows, queue, manifest):
    """Export a reviewed proof graph. Dependent packets retain all prerequisites."""
    row, = [r for r in rows if r['id'] == name]
    original, = [t for t in queue['tasks'] if t['id'] == name]
    shards = original.get('proof_shards', [])
    if not row['ready_for_statement'] or not 1 <= len(shards) <= min(queue['workers']['wave_size'], 10):
        raise ValueError('no bounded reviewed proof wave')
    validate_draft_dependencies(queue['tasks'])
    target = Path(directory)
    target.mkdir()
    snapshot, packets = {}, []
    for shard in shards:
        path = target / (shard['id'] + '.zip')
        packet(name, rows, queue, manifest, path, snapshot=snapshot, shard_id=shard['id'])
        packets.append(dict(**shard, archive=path.name, sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    index = dict(task=name, review=row['statement_review'], workers=queue['workers'],
                 packets=packets, evidence='reviewed_statement_only')
    (target/'index.json').write_text(json.dumps(index, sort_keys=True, indent=2)+'\n')


def wave(directory, rows, queue, manifest, prefix=''):
    """Export up to one wave of ready packets. Write the index last."""
    workers = queue['workers']
    size = workers['wave_size']
    if type(size) is not int or not 1 <= size <= 10:
        raise ValueError('invalid wave size')
    ready = [r['id'] for r in rows if r['ready_for_statement'] and r['id'].startswith(prefix)][:size]
    if not ready or any(not name.replace('-', '').isalnum() for name in ready):
        raise ValueError('empty wave or invalid packet ID')
    directory = Path(directory)
    directory.mkdir()
    packets = []
    snapshot = {}
    for name in ready:
        path = directory / (name + '.zip')
        packet(name, rows, queue, manifest, path, snapshot=snapshot)
        packets.append(dict(id=name, archive=path.name,
                            sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    index = dict(release=queue['release'], workers=workers, packets=packets,
                 evidence='statement_draft_only', gate=queue['review_gate'])
    (directory/'index.json').write_text(json.dumps(index, sort_keys=True, indent=2)+'\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ready', action='store_true', help='limit to unblocked statement drafts')
    export = parser.add_mutually_exclusive_group()
    export.add_argument('--wave', metavar='NEW_DIR', help='package the next ready wave with worker settings')
    export.add_argument('--proof-wave', nargs=2, metavar=('ID', 'NEW_DIR'))
    export.add_argument('--packet', nargs=2, metavar=('ID', 'NEW_ZIP'))
    parser.add_argument('--prefix', help='limit a wave to ready IDs beginning with this prefix')
    args = parser.parse_args()
    if args.prefix is not None and not args.wave:
        parser.error('--prefix requires --wave')
    queue, manifest = inventory()
    rows = list(assignments(queue, manifest))
    if args.proof_wave:
        proof_wave(*args.proof_wave, rows, queue, manifest)
        return
    if args.wave:
        wave(args.wave, rows, queue, manifest, args.prefix or "")
        return
    if args.packet:
        name, output = args.packet
        packet(name, rows, queue, manifest, output)
        return
    print(json.dumps({**queue, 'tasks': [r for r in rows if not args.ready or r['ready_for_statement']]},
                     indent=2))


if __name__ == '__main__':
    main()
