import copy
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from zipfile import ZipFile


api = runpy.run_path(str(Path(__file__).resolve().parents[1]/'scripts/l3-work.py'))


class Wave(unittest.TestCase):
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
                dep = job['draft_dependencies']['vm-root-fast']
                self.assertEqual(dep['kind'], 'reviewed_statement_draft_only')
                expected = {
                    'migration/l3-drafts/vm-root-fast/Header.sml':
                        '1caf5971299d12804aaca8234252a12e92427b12e92131cce3925142dd20aca1',
                    'migration/l3-drafts/vm-root-fast/Contracts.sml':
                        '495eae9439ff6d12fb1d4da368e700b33d99985098ecfa05d02815170041e899',
                }
                self.assertEqual(dep['files'], expected)
                for path, digest in expected.items():
                    contents = archive.read(path)
                    self.assertEqual(hashlib.sha256(contents).hexdigest(), digest)
                    self.assertEqual(job['inputs'][path], digest)
                self.assertEqual(job['evidence'], 'statement_draft_only')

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
            api['wave'](dest, rows, queue, manifest)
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
