import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from zipfile import ZipFile


api = runpy.run_path(str(Path(__file__).resolve().parents[1]/'scripts/l3-work.py'))


class Wave(unittest.TestCase):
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
                             dict(model='gpt-6-luna', reasoning_effort='high'))
            self.assertEqual(index['workers']['review_and_escalation'],
                             dict(model='gpt-6.3-astra', reasoning_effort='low'))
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
