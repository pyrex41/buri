"""Print resumable L3 statement assignments. This never evaluates proof evidence."""
import argparse
import hashlib
import json
from graphlib import TopologicalSorter
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]


def inventory():
    data = ROOT / 'migration'
    queue = json.loads((data / 'l3-queue.json').read_bytes())
    manifest = json.loads((data / 'l3-021.json').read_bytes())
    installed = json.loads((data / 'installed-021.json').read_bytes())
    if (queue['release'] != installed['revision'] or queue['source_kind'] != 'empirical'
            or queue["proof_authority"] != "HOL4"
            or queue["review_gate"] != "docs/shen-jit/scoped-proofs.md" or not (ROOT / queue['review_gate']).is_file()):
        raise ValueError('release, review or evidence boundary drift')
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
    graph = TopologicalSorter()
    for name, task in tasks.items():
        if not set(task['after']) <= tasks.keys():
            raise ValueError('unknown dependency for '+name)
        graph.add(name, *task['after'])
    available = set()
    for name in graph.static_order():
        task = tasks[name]
        waiting = sorted(set(task['after']) - available)
        if task['state'] in ('local_counterexample', 'local_conditional'):
            if (waiting or task['theorem'] not in manifest['goals']
                    or task['replay'] != 'make hol-l3-021'):
                raise ValueError('unbound local result '+name)
            available.add(name)
        elif task['state'] != 'UNKNOWN':
            raise ValueError('unrecognized scheduling state '+name)
        yield {**task, 'waiting_for': waiting,
               'ready_for_statement': not waiting and name not in available}



def packet(name, rows, queue, manifest, output):
    """Export a deterministic source packet. No agent response is loaded here."""
    task = next((r for r in rows if r['id'] == name), None)
    if not task or not task['ready_for_statement']:
        raise ValueError('not ready for statement drafting: '+name)
    installed = json.loads((ROOT/'migration/installed-021.json').read_bytes())
    paths = set(manifest['inputs']) | set(installed['inputs']) | {
        'tests/shen-jit/entry-v021.shen',
        'scripts/rv64-raise.py', 'migration/rv64-raise.json', 'migration/rv64-root.json',
        'scripts/rv64-call-bytes.py', 'migration/rv64-call-bytes.json',
        'scripts/bootstrap-hol4', 'scripts/bootstrap', 'flake.lock', 'flake.nix',
        'toolchain.lock.json', 'rocq-packages.lock', 'Makefile', 'scripts/l3-work.py',
        'migration/l3-021.json', 'migration/l3-queue.json', 'migration/ISA.md',
        'docs/shen-jit/dispatch.md', queue['review_gate'], 'AGENTS.md',
    }
    # Include source drafts for review only. They never enter the replay manifest.
    drafts = {}
    for part, digest in task.get('draft', {}).items():
        if part not in ('Header.sml', 'Projection.sml', 'Contracts.sml') or not name.replace('-', '').isalnum():
            raise ValueError('invalid draft path')
        drafts['migration/l3-drafts/'+name+'/'+part] = digest
    paths.update(drafts)
    paths.add('migration/rv64-primitives.json')
    if name == 'run-arity-connection':
        paths.update({'scripts/rv64-primitives.py', 'rocq/JitBytecode.v'})
    files = {path: (ROOT/path).read_bytes() for path in sorted(paths)}
    if sum(map(len, files.values())) > 16 * 1024 * 1024:
        raise ValueError('oversized packet')
    hashes = {path: hashlib.sha256(data).hexdigest() for path, data in files.items()}
    for group in (manifest, installed):
        if any(hashes[k] != v for k, v in group['inputs'].items()):
            raise ValueError('changed input while packaging')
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
    trace = json.loads(files['migration/rv64-entry.json'])
    if hashes['tests/shen-jit/entry-v021.shen'] != trace['fixture_sha256']:
        raise ValueError('changed capture fixture while packaging')
    assignment = dict(task=task, release=queue['release'], evidence='statement_draft_only',
                      workers=queue['workers'], gate=queue['review_gate'], replay='make hol-l3-021',
                      prerequisites=queue['prerequisites'], inputs=hashes)
    files['assignment.json'] = (json.dumps(assignment, sort_keys=True, indent=2)+'\n').encode()
    with ZipFile(output, 'x', compression=ZIP_DEFLATED) as archive:
        for path, data in files.items():
            info = ZipInfo(path)
            info.create_system = 3
            executable = path != 'assignment.json' and (ROOT/path).stat().st_mode & 0o111
            info.external_attr = (0o100755 if executable else 0o100644) << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED)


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
    for name in ready:
        path = directory / (name + '.zip')
        packet(name, rows, queue, manifest, path)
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
    export.add_argument('--packet', nargs=2, metavar=('ID', 'NEW_ZIP'))
    parser.add_argument('--prefix', help='limit a wave to ready IDs beginning with this prefix')
    args = parser.parse_args()
    if args.prefix is not None and not args.wave:
        parser.error('--prefix requires --wave')
    queue, manifest = inventory()
    rows = list(assignments(queue, manifest))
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
