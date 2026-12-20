from pathlib import Path
import runpy
import json
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
api = runpy.run_path(str(ROOT/'scripts/proof-package.py'))


class Packages(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.specs = list(api['packages']())
        cls.demo = cls.specs[-1]
        cls.data = api['files'](cls.demo)

    def test_partition(self):
        ids = []
        for spec in self.specs[:-1]:
            name,stage,items = spec
            self.assertTrue(1 <= len(items) <= 4)
            self.assertEqual(len({j['source']['path'] for j in items}),1)
            self.assertIn(stage,('translate','review'))
            ids.extend(j['id'] for j in items)
            if stage=='review':
                data=api['files'](spec)
                self.assertIn('theory/buriTerm.sml',data)
        self.assertCountEqual(ids,api['QUEUE']['inventory']().keys())

    def test_lps_packet_identity(self):
        names = set()
        for name, stage, items in self.specs:
            if not name.startswith('LinuxProcessSemantics.'):
                continue
            self.assertNotIn(name, names)
            names.add(name)
            self.assertEqual(len({j['source']['path'] for j in items}), 1)
            for item in items:
                capture = item['capture']['lps930']
                self.assertTrue(name.startswith(capture['module'] + '-'))
                self.assertEqual(len(capture['object']), 64)
                self.assertTrue(capture['queries'])
        self.assertTrue(names)

    def test_release_reviews(self):
        terms = json.loads((ROOT/'migration/entry-v021.json').read_text())['release_goals']
        ids = []
        for spec in api['selected_packages'](release=True):
            name, stage, items = spec
            self.assertEqual(stage, 'review')
            self.assertTrue(0 < len(items) <= api['COUNT'])
            self.assertEqual(api['find'](name), spec)
            data = api['files'](spec)
            self.assertIn('theory/buriRVArithmetic021Script.sml', data)
            self.assertIn('theory/buriRVFunction021Script.sml', data)
            self.assertIn('theory/buriRuntime021Script.sml', data)
            notes = json.loads(data['source/review.json'])
            self.assertEqual(notes['evidence'], 'agent_review_only')
            self.assertEqual(set(notes['reviews']), {item['id'] for item in items})
            for item in items:
                self.assertEqual(item['proof'], 'UNKNOWN')
                if item['id'] == 'Entry021.inline_alloc_failure':
                    self.assertEqual(notes['reviews'][item['id']]['verdict'], 'issue')
                self.assertIn(item['proof_gate'], ('eligible','replay'))
                note = notes['reviews'][item['id']]
                self.assertIn(note['verdict'], ('issue', 'unknown', 'model_consistent'))
                for key in ('source', 'scope', 'gap'):
                    self.assertTrue(note[key].strip())
            sources = json.loads(data['source/migration/entry-v021.json'])['sources']
            for filename in ('value.h', 'objects.c', 'heap.c', 'vm.h'):
                self.assertIn('src/runtime/' + filename, sources)
            for kind in ('entry', 'exits', 'memory'):
                self.assertIn(f'theory/rv64-{kind}.tsv', data)
            manifest = json.loads(data['package.json'])
            for key, digest in manifest['terms'].items():
                self.assertEqual(digest, terms[key])
                ids.append(key)
            with self.assertRaises(ValueError):
                api['files']((name, 'solve', items))
        self.assertCountEqual(ids, terms.keys())
        with self.assertRaises(ValueError):
            list(api['selected_packages'](jit=True, release=True))

    def test_jit_subset(self):
        schedule = runpy.run_path(str(ROOT/'scripts/hol-queue.py'))['jit_rows']()
        paths = {row['source'] for row in schedule}
        selected = list(api['selected_packages'](True))
        self.assertCountEqual(selected, [spec for spec in self.specs if spec[2] and
                              spec[2][0]['source']['path'] in paths])
        self.assertTrue(any(s[0].startswith('JitBytecode-') for s in selected))
        self.assertFalse(any(s[0].startswith('Chez') or s[1]=='solve' for s in selected))

    def test_dependent_signatures(self):
        definitions = json.loads((ROOT/'migration/proof-definitions.json').read_text())
        pending = {key for key, meta in definitions.items() if meta.get('pending_translation')}
        covered = []
        for spec in self.specs:
            ids = {job['id'].removeprefix('Buri.') for job in spec[2]} & pending
            if not ids:
                continue
            self.assertEqual(spec[1], 'translate')
            data = api['files'](spec)
            index = json.loads(data['source/migration/scheme-types/index.json'])
            for key in ids:
                module, label = key.split('.', 1)
                record = index[module]
                raw = data['source/migration/scheme-types/'+module+'.txt']
                self.assertIn(label.encode(), raw.splitlines())
                self.assertEqual(api['sha'](raw), record['output'])
                self.assertEqual(api['sha'](data['source/rocq/'+module+'.v']), record['source'])
                self.assertIn(key, record['goals'])
                covered.append(key)
        self.assertCountEqual(covered, pending)

    def test_review_dependencies(self):
        for module, dependencies in {
            'EquationBridge': ['Arithmetic'],
            'NativeOutput': ['NativeArithmetic'],
            'WireTests': ['Wire', 'Normalize', 'Resolve', 'NativeValidation', 'NativeArithmetic'],
            'SourceReader': ['Encoder', 'Wire', 'EncoderSource', 'EncoderFrontend'],
        }.items():
            packet = api['files'](api['find'](module + '-review-001'))
            for dep in dependencies:
                self.assertIn('source/rocq/' + dep + '.v', packet)

    def test_returns(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'agent'
            api['write'](root,self.data)
            ret=root/'return'
            with self.assertRaisesRegex(ValueError,'handoff'):
                api['receive'](self.demo,ret,True)
            (ret/'notes.txt').write_text('Deferred')
            self.assertEqual(api['receive'](self.demo,ret,True)['notes.txt'],b'Deferred')
            with self.assertRaisesRegex(ValueError,'stale'):
                api['receive'](self.specs[0],ret,True)
            (ret/'proof.plan').write_bytes(b'x'*65537)
            with self.assertRaisesRegex(ValueError,'oversized'):
                api['receive'](self.demo,ret,True)
            (ret/'proof.plan').unlink()
            (ret/'proof.plan').symlink_to('notes.txt')
            with self.assertRaisesRegex(ValueError,'regular'):
                api['receive'](self.demo,ret,True)
            (ret/'untrusted.sml').touch()
            with self.assertRaisesRegex(ValueError,'unexpected'):
                api['receive'](self.demo,ret,True)

    def test_gate(self):
        spec=next(s for s in self.specs if s[1]=='review')
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'agent'
            api['write'](root,api['files'](spec))
            with self.assertRaisesRegex(ValueError,'blocked pending G1'):
                api['receive'](spec,root/'return',False)

    def test_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'agent'
            api['write'](root,self.data)
            ret=root/'return'
            # Altering worker-side theory files cannot change trusted replay.
            (root/'theory/buriPackageDemoScript.sml').write_text('invalid worker code')
            one='Demo.reflexive\tGEN THEN REFL\n'
            two='Demo.transitive\tMETIS\n'
            for mutation in (one,two+one,one+one,one+two.replace('METIS','CHEAT'),
                             one+two.replace('METIS','REFL')):
                (ret/'proof.plan').write_text(mutation)
                with self.assertRaises(subprocess.CalledProcessError):
                    api['receive'](self.demo,ret,False)
            (ret/'proof.plan').write_text(one+two)
            api['receive'](self.demo,ret,False)


if __name__=='__main__':
    unittest.main()
