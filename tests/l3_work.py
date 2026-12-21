import copy
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from zipfile import ZipFile
from unittest.mock import patch


api = runpy.run_path(str(Path(__file__).resolve().parents[1]/'scripts/l3-work.py'))


class Wave(unittest.TestCase):
    def test_statement_comparison(self):
        compare = runpy.run_path(str(api['ROOT']/'scripts/compare-l3-terms.py'))['compare']
        reviewed = b'T.a\tleft\nT.b\tright\n'
        subset = b'Entry.a\tleft\n'
        report = compare(reviewed, subset, b'T', b'Entry')
        self.assertEqual(report, {'matched': ['a'], 'missing': ['b'],
                                  'proof_validity': 'NOT_EVALUATED'})
        for bad in (b'', subset[:-1], subset*2, reviewed, b'Entry.a\tright\n',
                    b'Entry.c\tleft\n', b'Entry.a\tleft\tfoo\n'):
            with self.assertRaises(ValueError):
                compare(reviewed, bad, b'T', b'Entry')

    def test_candidate_provenance(self):
        root = api['ROOT']
        tasks = json.loads((root/'migration/l3-queue.json').read_bytes())['tasks']
        records = json.loads((root/'migration/allocator-candidates.json').read_bytes())
        for name in records:
            changed_tasks = copy.deepcopy(tasks)
            review = next(t['statement_review'] for t in changed_tasks if t['id'] == name)
            del review['sources']['Header.sml']
            with self.assertRaisesRegex(ValueError, 'review sources'):
                api['candidate_inputs'](records, changed_tasks, lambda path: (root/path).read_bytes())
            for mutation in ('reviewer', 'missing', 'duplicate', 'extra', 'proof', 'terms'):
                with self.subTest(task=name, mutation=mutation):
                    changed = copy.deepcopy(records)
                    row = changed[name]
                    if mutation == 'reviewer':
                        row['reviewer'] = 'stale'
                    elif mutation == 'missing':
                        (row['pending'] or row['expected']).pop()
                    elif mutation == 'duplicate':
                        row['pending'].extend(row['expected'])
                    elif mutation == 'extra':
                        row['inputs']['hol4/allocator/extra.sml'] = '0'*64

                    def read(path):
                        data = (root/path).read_bytes()
                        if '/'+name+'/' in path and ((mutation == 'proof' and path.endswith('/Proof.sml')) or
                                (mutation == 'terms' and path.endswith('/reviewed.tsv'))):
                            return data + b' '
                        return data

                    with self.assertRaises(ValueError):
                        api['candidate_inputs'](changed, tasks, read)

    def test_allocator_store_helper_pins(self):
        root = api['ROOT']
        tasks = json.loads((root/'migration/l3-queue.json').read_bytes())['tasks']
        records = json.loads((root/'migration/allocator-candidates.json').read_bytes())
        for path in ('hol4/allocator/StoreOrder.sml',
                     'hol4/allocator/vm-root-allocator-guard/SavedOrder.sml'):
            def read(name):
                return (root/name).read_bytes() + (b' ' if path == name else b'')
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, 'changed allocator candidate'):
                api['candidate_inputs'](records, tasks, read)
        changed = copy.deepcopy(records)
        del changed['vm-root-malloc-prefix']['inputs']['hol4/allocator/StoreOrder.sml']
        with self.assertRaisesRegex(ValueError, 'wrong allocator candidate inputs'):
            api['candidate_inputs'](changed, tasks, lambda name: (root/name).read_bytes())

    def test_reviewed_guard_packet(self):
        queue, manifest = api['inventory']()
        name = 'vm-root-allocator-guard'
        task = next(t for t in queue['tasks'] if t['id'] == name)
        rows = [dict(task, ready_for_statement=True)]
        with tempfile.TemporaryDirectory() as tmp:
            packet = Path(tmp)/'guard.zip'
            stale = copy.deepcopy(queue)
            next(t for t in stale['tasks'] if t['id'] == name)['statement_review']['reviewer'] = 'stale'
            snapshot = {'migration/l3-queue.json': (json.dumps(stale).encode(), False)}
            with self.assertRaisesRegex(ValueError, 'queue changed'):
                api['packet'](name, rows, queue, manifest, packet, snapshot=snapshot)
            changed = copy.deepcopy(rows)
            changed[0]['statement_review']['reviewer'] = 'stale'
            with self.assertRaisesRegex(ValueError, 'stale assignment'):
                api['packet'](name, changed, queue, manifest, packet)
            missing = copy.deepcopy(manifest)
            del missing['inputs']['migration/allocator-candidates.json']
            snapshot = {'migration/l3-021.json': (json.dumps(missing).encode(), False)}
            with self.assertRaisesRegex(ValueError, 'changed candidate index'):
                api['packet'](name, rows, queue, missing, packet, snapshot=snapshot)
            with self.assertRaisesRegex(ValueError, 'completed task has no draft packet'):
                api['packet'](name, rows, queue, manifest, packet)
        for key, value in [('terms_sha256', '0'*64), ('sources', {}), ('goals', 7)]:
            changed = copy.deepcopy(task)
            changed['statement_review'][key] = value
            with self.assertRaises(ValueError):
                api['validate_draft_dependencies']([changed])

    def test_allocator_inventory_registered_and_size_ready(self):
        queue, manifest = api['inventory']()
        self.assertEqual(len(manifest['goals']), 304)
        rows = {row['id']: row for row in api['assignments'](queue, manifest)}
        expected = {'vm-root-allocator-guard': 8,
                    'vm-root-malloc-prefix': 4,
                    'vm-root-growth-guard': 4}
        for name, count in expected.items():
            task = rows[name]
            self.assertEqual(task['state'], 'local_conditional')
            self.assertEqual(len(task['theorems']), count)
            self.assertTrue(all(label in manifest['goals'] for label in task['theorems']))
        self.assertTrue(rows['vm-root-allocator-size']['ready_for_statement'])
        self.assertEqual(rows['vm-root-allocator-size']['waiting_for'], [])

        records = json.loads((api['ROOT']/'migration/allocator-candidates.json').read_bytes())
        missing = copy.deepcopy(manifest)
        del missing['goals'][rows['vm-root-malloc-prefix']['theorems'][0]]
        with self.assertRaisesRegex(ValueError, 'unregistered allocator goal'):
            api['candidate_inputs'](records, queue['tasks'],
                                   lambda path: (api['ROOT']/path).read_bytes(), missing)

    def test_size_wave_partitions_reviewed_goals(self):
        name = 'vm-root-allocator-size'
        queue, manifest = api['inventory']()
        rows = list(api['assignments'](queue, manifest))
        task = next(t for t in rows if t['id'] == name)
        review = task['statement_review']
        path = 'migration/l3-drafts/' + name + '/reviewed.tsv'
        terms = (api['ROOT']/path).read_bytes()
        labels = [line.split(b'\t')[0].decode() for line in terms.splitlines()]
        self.assertEqual(len(labels), 14)
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp)/'wave'
            api['proof_wave'](name, target, rows, queue, manifest)
            index = json.loads((target/'index.json').read_text())
            self.assertEqual(index['review'], review)
            self.assertEqual(len(index['packets']), 10)
            assigned = []
            for shard in index['packets']:
                packet = target/shard['archive']
                self.assertEqual(hashlib.sha256(packet.read_bytes()).hexdigest(), shard['sha256'])
                with ZipFile(packet) as archive:
                    self.assertEqual(archive.read(path), terms)
                    job = json.loads(archive.read('assignment.json'))
                    self.assertEqual(job['evidence'], 'reviewed_statement_only')
                    self.assertEqual(job['replay_scope'], 'registered_prerequisites_only')
                    self.assertEqual(job['candidate_replay'], 'make hol-size-candidates')
                    self.assertIn('hol4/allocator/vm-root-allocator-size/Arithmetic.sml', archive.namelist())
                    for key in ('id', 'goals', 'after', 'state'):
                        self.assertEqual(job['proof_shard'][key], shard[key])
                    assigned.extend(shard['goals'])
            self.assertCountEqual(assigned, labels)
        for key, value in [('id', '../escape'), ('id', task['proof_shards'][1]['id']),
                           ('after', ['word-limit']), ('goals', [labels[0]]),
                           ('goals', [labels[0], labels[0]]), ('state', 'proved')]:
            shards = copy.deepcopy(task['proof_shards'])
            shards[0][key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                api['validate_shards'](shards, terms)

    def test_size_candidates_partition(self):
        root = api['ROOT']
        record = json.loads((root/'migration/allocator-size-candidates.json').read_bytes())
        expected = {'allocator_size_' + name for name in (
            'limit_word_projection', 'received_word_wrap_witness',
            'nonnull_same_state_comparison', 'null_same_state_comparison',
            'nonnull_oversized_entry_witness', 'null_oversized_entry_witness',
            'nonnull_oversize_returns_null', 'null_oversize_returns_null',
            'existing_backing_success_bound', 'null_backing_success_bound',
            'existing_growth_request_bound', 'null_fallback_or_growth_bound')}
        self.assertCountEqual(record['expected'], expected)
        self.assertCountEqual(record['pending'], [
            'allocator_size_existing_success_trace_witness',
            'allocator_size_small_success_trace_witness'])
        for part in ('Compare', 'RequestBridge', 'Arithmetic', 'Witness', 'CodeFrame', 'ErrnoStore', 'Restore', 'Readback', 'ErrnoCall', 'ErrnoMoves', 'Suffix', 'Rejection', 'HeaderReads'):
            path = 'hol4/allocator/vm-root-allocator-size/' + part + '.sml'
            self.assertEqual(record['inputs'][path], hashlib.sha256((root/path).read_bytes()).hexdigest())

    def test_allocator_size_replay_inputs(self):
        queue, manifest = api['inventory']()
        rows = list(api['assignments'](queue, manifest))
        with tempfile.TemporaryDirectory() as tmp:
            packet = Path(tmp)/'size.zip'
            api['packet']('vm-root-allocator-size', rows, queue, manifest, packet)
            with ZipFile(packet) as archive:
                job = json.loads(archive.read('assignment.json'))
                self.assertEqual(job['evidence'], 'statement_draft_only')
                unpacked = Path(tmp)/'unpacked'
                archive.extractall(unpacked)
                local = runpy.run_path(str(unpacked/'scripts/l3-work.py'))
                self.assertEqual(local['inventory'](), (queue, manifest))
                errno = archive.read('migration/rv64-errno.json')
                self.assertEqual(hashlib.sha256(errno).hexdigest(), queue['errno_bytes_sha256'])
                self.assertEqual(job['inputs']['migration/rv64-errno.json'], queue['errno_bytes_sha256'])
                packets = json.loads(archive.read('migration/allocator-candidates.json'))
                for record in packets.values():
                    for path, digest in record['inputs'].items():
                        self.assertEqual(hashlib.sha256(archive.read(path)).hexdigest(), digest)
                        self.assertEqual(job['inputs'][path], digest)

    def test_allocator_guard_projection(self):
        root = Path(__file__).resolve().parents[1]
        raw = (root/'migration/rv64-allocator.json').read_bytes()
        self.check_projection(raw, 'vm-root-allocator-guard',
                              [*range(0x4e1f6, 0x4e216), *range(0x4e228, 0x4e232)])
        self.check_projection(raw, 'vm-root-malloc-prefix', range(0x4d64e, 0x4d668))

    def check_projection(self, raw, name, addresses):
        source = api['draft_path'](name, 'Contracts.sml').read_text()
        validate = api['validate_guard_bytes']
        validate(raw, source, name)
        for pc in addresses:
            marker = f'(0x{pc:x}w,0x'
            before, found, after = source.partition(marker)
            self.assertTrue(found)
            byte = int(after[:2], 16)
            for mutant in (source.replace(marker, f'(0x{pc+1:x}w,0x'),
                           before + marker + f'{byte ^ 1:02x}' + after[2:]):
                with self.subTest(pc=pc), self.assertRaises(ValueError):
                    validate(raw, mutant, name)

    def test_size_model_symbol_projections(self):
        root = api['ROOT'] / 'migration'
        allocator = (root/'rv64-allocator.json').read_bytes()
        errno = (root/'rv64-errno.json').read_bytes()
        header = (root/'l3-drafts/vm-root-allocator-size/Header.sml').read_text()
        validate = api['validate_size_bytes']
        validate(allocator, errno, header)
        for pc in (0x4e1f6, 0x4e575, 0x4d64e, 0x4d92b, 0x4caa6, 0x4caad):
            marker = f'(0x{pc:x}w,0x'
            before, after = header.split(marker)
            for mutated in (before + marker + f'{int(after[:2], 16) ^ 1:02x}' + after[2:],
                            before + '(0x0w,0x' + after):
                with self.subTest(pc=pc), self.assertRaisesRegex(ValueError, 'projection drift'):
                    validate(allocator, errno, mutated)

    def test_errno_binding(self):
        root = api['ROOT']
        queue, manifest = api['inventory']()
        rows = list(api['assignments'](queue, manifest))
        lock = json.loads((root/'ports/shen-jit/v021.lock.json').read_bytes())
        path = 'migration/rv64-errno.json'
        artifact = json.loads((root/path).read_bytes())
        symbol = artifact['symbols'][0]
        symbol['data'] = '00' * 8
        symbol['data_sha256'] = hashlib.sha256(bytes(8)).hexdigest()
        altered = json.dumps(artifact).encode()
        with self.assertRaisesRegex(ValueError, 'errno helper bytes drift'):
            api['validate_errno_artifact'](altered, hashlib.sha256(altered).hexdigest(),
                                           lock, queue['release'])
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, 'changed size replay input'):
                api['packet']('vm-root-allocator-size', rows, queue, manifest,
                              Path(tmp)/'size.zip', snapshot={path: (altered, False)})

    def test_allocator_artifact_mutations_rejected(self):
        root = Path(__file__).resolve().parents[1]
        queue = json.loads((root/'migration/l3-queue.json').read_bytes())
        lock = json.loads((root/'ports/shen-jit/v021.lock.json').read_bytes())
        raw = (root/'migration/rv64-allocator.json').read_bytes()
        artifact = json.loads(raw)
        validate = api['validate_allocator_artifact']
        validate(raw, queue['allocator_bytes_sha256'], lock, queue['release'])
        mutations = []
        changed = copy.deepcopy(artifact); changed['execution'] = 'OBSERVED'; mutations.append(changed)
        changed = copy.deepcopy(artifact); changed['release'] = 'v0.22'; mutations.append(changed)
        changed = copy.deepcopy(artifact); changed['symbols'].pop(); mutations.append(changed)
        changed = copy.deepcopy(artifact); changed['symbols'][0]['size'] += 1; mutations.append(changed)
        changed = copy.deepcopy(artifact); changed['symbols'][1]['address'] += 4; mutations.append(changed)
        changed = copy.deepcopy(artifact); changed['symbols'][2]['load_mapping']['vaddr'] += 1; mutations.append(changed)
        changed = copy.deepcopy(artifact); changed['symbols'][0]['load_mapping']['offset'] = False; mutations.append(changed)
        for changed in mutations:
            encoded = json.dumps(changed, sort_keys=True).encode()
            with self.subTest(change=changed.get('execution', changed.get('release', 'symbol metadata'))):
                with self.assertRaises(ValueError):
                    validate(encoded, hashlib.sha256(encoded).hexdigest(), lock, queue['release'])

    def test_packet_contains_reproducible_allocator_inputs(self):
        queue, manifest = api['inventory']()
        rows = list(api['assignments'](queue, manifest))
        ready = next((row for row in rows if row['ready_for_statement']), None)
        if ready is None:
            self.skipTest('no ready packet')
        required = {'scripts/rv64-allocator.py', 'tests/rv64_allocator.py',
                    'migration/rv64-allocator.json', 'tests/l3_preflight.py'}
        with tempfile.TemporaryDirectory() as tmp:
            archive_path = Path(tmp)/'packet.zip'
            api['packet'](ready['id'], rows, queue, manifest, archive_path)
            with ZipFile(archive_path) as archive:
                names = set(archive.namelist())
                self.assertTrue(required <= names)
                for name in required:
                    data = archive.read(name)
                    self.assertEqual(hashlib.sha256(data).hexdigest(),
                                     json.loads(archive.read('assignment.json'))['inputs'][name])

    def test_draft_dependency_guards(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fast_dir = root/'migration/l3-drafts/vm-root-fast'
            handoff_dir = root/'migration/l3-drafts/overflow-root-handoff'
            fast_dir.mkdir(parents=True)
            handoff_dir.mkdir(parents=True)
            fast_bytes = b'fast header reviewed draft\n'
            handoff_bytes = b'handoff header\n'
            (fast_dir/'Header.sml').write_bytes(fast_bytes)
            (handoff_dir/'Header.sml').write_bytes(handoff_bytes)
            fast_hash = hashlib.sha256(fast_bytes).hexdigest()
            handoff_hash = hashlib.sha256(handoff_bytes).hexdigest()
            fast = {'id': 'vm-root-fast', 'after': [], 'draft': {'Header.sml': fast_hash}}
            handoff = {
                'id': 'overflow-root-handoff', 'after': [],
                'draft': {'Header.sml': handoff_hash},
                'draft_dependencies': {
                    'vm-root-fast': {
                        'kind': 'reviewed_statement_draft_only',
                        'files': {'Header.sml': fast_hash},
                    },
                },
            }
            api['validate_draft_dependencies']([fast, handoff], root)

            (fast_dir/'Header.sml').unlink()
            with self.assertRaisesRegex(ValueError, 'missing draft'):
                api['validate_draft_dependencies']([fast, handoff], root)
            outside = root.parent/(root.name+'-outside.sml')
            outside.write_bytes(fast_bytes)
            (fast_dir/'Header.sml').symlink_to(outside)
            with self.assertRaisesRegex(ValueError, 'draft path escapes repository'):
                api['validate_draft_dependencies']([fast, handoff], root)
            (fast_dir/'Header.sml').unlink()
            outside.unlink()
            (fast_dir/'Header.sml').write_bytes(b'tampered\n')
            with self.assertRaisesRegex(ValueError, 'changed statement draft'):
                api['validate_draft_dependencies']([fast, handoff], root)
            (fast_dir/'Header.sml').write_bytes(fast_bytes)

            handoff['draft_dependencies']['vm-root-fast']['files']['../escape.sml'] = fast_hash
            with self.assertRaisesRegex(ValueError, 'invalid draft path'):
                api['validate_draft_dependencies']([fast, handoff], root)
            handoff['draft_dependencies']['vm-root-fast']['files'] = {'Header.sml': fast_hash}
            fast['draft_dependencies'] = {
                'overflow-root-handoff': {
                    'kind': 'reviewed_statement_draft_only',
                    'files': {'Header.sml': handoff_hash},
                },
            }
            with self.assertRaisesRegex(ValueError, 'cyclic task or draft dependency'):
                api['validate_draft_dependencies']([fast, handoff], root)

    def test_handoff_packet_binds_reviewed_vm_root_fast_draft(self):
        queue, manifest = api['inventory']()
        rows = list(api['assignments'](queue, manifest))
        handoff = next(row for row in rows if row['id'] == 'overflow-root-handoff')
        if not handoff['ready_for_statement']:
            self.skipTest('handoff statement draft is blocked by current queue')
        self.assertNotIn('vm-root-fast', handoff['waiting_for'])
        with tempfile.TemporaryDirectory() as tmp:
            first = Path(tmp)/'handoff-a.zip'
            second = Path(tmp)/'handoff-b.zip'
            api['packet']('overflow-root-handoff', rows, queue, manifest, first)
            api['packet']('overflow-root-handoff', rows, queue, manifest, second)
            self.assertEqual(first.read_bytes(), second.read_bytes())
            with ZipFile(first) as archive:
                job = json.loads(archive.read('assignment.json'))
                record = json.loads(archive.read('migration/fast-candidates.json'))
                self.assertEqual(record['pending'], ['vm_root_fast_24'])
                for path, pin in record['inputs'].items():
                    self.assertEqual(hashlib.sha256(archive.read(path)).hexdigest(), pin)
                dep = job['draft_dependencies']['vm-root-fast']
                self.assertEqual(dep['kind'], 'reviewed_statement_draft_only')
                expected = {
                    'migration/l3-drafts/vm-root-fast/Header.sml':
                        '1caf5971299d12804aaca8234252a12e92427b12e92131cce3925142dd20aca1',
                    'migration/l3-drafts/vm-root-fast/Contracts.sml':
                        '495eae9439ff6d12fb1d4da368e700b33d99985098ecfa05d02815170041e899',
                }
                expected['migration/l3-drafts/vm-root-fast/typed.tsv'] = (
                    '04ad57b9ba16e29e43b05462e79e1fd50604091634c9ba6de4f90e79a3e7c67c')
                typed = archive.read('migration/l3-drafts/overflow-root-handoff/typed.tsv')
                self.assertEqual(hashlib.sha256(typed).hexdigest(),
                    '06eff7c553b5feabe8149c8d2241991dc306bd1effdf632211afc8591cb73503')
                self.assertEqual(dep['files'], expected)
                for path, digest in expected.items():
                    contents = archive.read(path)
                    self.assertEqual(hashlib.sha256(contents).hexdigest(), digest)
                    self.assertEqual(job['inputs'][path], digest)
                self.assertEqual(job['evidence'], 'statement_draft_only')

    def test_candidate_commands(self):
        queue, manifest = api['inventory']()
        snapshot = {}
        with tempfile.TemporaryDirectory() as tmp:
            for name, target, tasks in [
                ('vm-root-fast', 'fast', ['vm-root-fast']),
                ('overflow-root-handoff', 'fast', ['vm-root-fast']),
            ]:
                task = next(t for t in queue['tasks'] if t['id'] == name)
                rows = [dict(task, ready_for_statement=True)]
                packet = Path(tmp)/(name+'.zip')
                api['packet'](name, rows, queue, manifest, packet, snapshot=snapshot)
                with ZipFile(packet) as archive:
                    job = json.loads(archive.read('assignment.json'))
                    self.assertEqual(job['replay'], 'make hol-l3-021')
                    self.assertEqual(job['candidate_replay'], 'make hol-'+target+'-candidates')
                    self.assertEqual(job['candidate_tasks'], tasks)
                    self.assertIn('hol-'+target+'-candidates:', archive.read('Makefile').decode())
                    self.assertIn(job['candidate_replay'], archive.read('docs/BUILD.md').decode())

    def test_completed_allocator_packets_are_rejected(self):
        queue, manifest = api['inventory']()
        rows = list(api['assignments'](queue, manifest))
        with tempfile.TemporaryDirectory() as tmp:
            for name in ('vm-root-allocator-guard', 'vm-root-malloc-prefix',
                         'vm-root-growth-guard'):
                forged = [dict(next(row for row in rows if row['id'] == name),
                               ready_for_statement=True)]
                with self.subTest(task=name), self.assertRaisesRegex(
                        ValueError, 'completed task has no draft packet'):
                    api['packet'](name, forged, queue, manifest,
                                  Path(tmp)/(name+'.zip'))

    def test_fast_candidate_snapshot(self):
        queue, manifest = api['inventory']()
        rows = list(api['assignments'](queue, manifest))
        with tempfile.TemporaryDirectory() as tmp:
            for path in ('hol4/fast/Branch.sml', 'hol4/fast/Witness.sml',
                         'migration/fast-candidates.json'):
                snapshot = {path: (b'changed', False)}
                with self.subTest(path=path), self.assertRaisesRegex(ValueError, 'fast candidate'):
                    api['packet']('vm-root-fast', rows, queue, manifest,
                                  Path(tmp)/'packet.zip', snapshot=snapshot)

    def test_typed_snapshots(self):
        tasks = json.loads((api['ROOT']/'migration/l3-queue.json').read_bytes())['tasks']
        for name in ('vm-root-fast', 'overflow-root-handoff'):
            for key, value in [('sources', {}), ('terms_sha256', '0'*64), ('labels', []), ('reviewer', ''), ('stage', 'post_proof')]:
                changed = copy.deepcopy(tasks)
                next(t for t in changed if t['id'] == name)['typed_snapshot'][key] = value
                with self.subTest(name=name, key=key), self.assertRaisesRegex(ValueError, 'typed snapshot'):
                    api['validate_draft_dependencies'](changed)

    def test_draft_hash(self):
        queue, manifest = api['inventory']()
        rows = list(api['assignments'](queue, manifest))
        for row in rows:
            if row['ready_for_statement'] and row.get('draft'):
                row['draft']['Header.sml'] = '0' * 64
                with tempfile.TemporaryDirectory() as tmp:
                    with self.assertRaisesRegex(ValueError, 'changed statement draft'):
                        api['packet'](row['id'], rows, queue, manifest, Path(tmp)/'bad.zip')
                return
        self.skipTest('no ready packet has a draft')

    def test_wave_prefix(self):
        queue, manifest = api['inventory']()
        rows = list(api['assignments'](queue, manifest))
        ids = [r['id'] for r in rows if r['ready_for_statement'] and r['id'].startswith('vm-root-')]
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)/'selected'
            with self.assertRaises(ValueError):
                api['wave'](dest, rows, queue, manifest, 'missing-packet-')
            self.assertFalse(dest.exists())
            if ids:
                api['wave'](dest, rows, queue, manifest, 'vm-root-')
                index = json.loads((dest/'index.json').read_bytes())
                self.assertEqual([r['id'] for r in index['packets']], ids[:queue['workers']['wave_size']])

    def test_assignments(self):
        queue, manifest = api['inventory']()
        fast = next(task for task in queue['tasks'] if task['id'] == 'vm-root-fast')
        self.assertIn('vm-root-image-all', fast['after'])
        rows = list(api['assignments'](queue, manifest))
        ready = [r['id'] for r in rows if r['ready_for_statement']]
        if not ready:
            with self.assertRaises(ValueError):
                api['wave']('unused', rows, queue, manifest)
            return
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)/'next'
            original = Path.read_bytes
            reads = []
            def track(path):
                if path == api['ROOT']/'migration/installed-021.json':
                    reads.append(path)
                return original(path)
            with patch.object(Path, 'read_bytes', track):
                api['wave'](dest, rows, queue, manifest)
            self.assertEqual(len(reads), 1)
            standalone = Path(tmp)/'standalone.zip'
            api['packet'](ready[0], rows, queue, manifest, standalone)
            self.assertEqual(standalone.read_bytes(), (dest/(ready[0]+'.zip')).read_bytes())
            with self.assertRaises(FileExistsError):
                api['wave'](dest, rows, queue, manifest)
            index = json.loads((dest/'index.json').read_bytes())
            self.assertEqual(index['evidence'], 'statement_draft_only')
            self.assertEqual(index['workers']['wave_size'], 10)
            self.assertEqual([p['id'] for p in index['packets']], ready[:10])
            self.assertEqual(index['workers']['first_pass'],
                             dict(model='gpt-6-luna', reasoning_effort='high',
                                  scope='code_and_repairs'))
            self.assertEqual(index['workers']['review_and_advice'],
                             dict(model='gpt-6.3-astra', reasoning_effort='low',
                                  scope='review_and_advice_only'))
            self.assertTrue(index['workers']['independent_review'])
            for record in index['packets']:
                path = dest/record['archive']
                self.assertEqual(record['sha256'], hashlib.sha256(path.read_bytes()).hexdigest())
                with ZipFile(path) as archive:
                    job = json.loads(archive.read('assignment.json'))
                    self.assertEqual(job['task']['id'], record['id'])
                    self.assertEqual(job['task']['state'], 'UNKNOWN')
                    self.assertFalse(job['task']['waiting_for'])
                    self.assertEqual(job['workers'], index['workers'])
                    self.assertEqual(job['evidence'], 'statement_draft_only')
                    for name, digest in job['inputs'].items():
                        self.assertEqual(hashlib.sha256(archive.read(name)).hexdigest(), digest)


if __name__ == '__main__':
    unittest.main()
