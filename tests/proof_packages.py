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

    def test_production_gate_mutations(self):
        wave = runpy.run_path(str(ROOT/'scripts/production-wave.py'))['wave']
        jobs, files = wave()
        self.assertEqual(len(jobs), 42)
        self.assertTrue(all(state == 'replay' for state in jobs.values()))
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp)
            wave.__globals__['DATA'] = data
            for name in ('entry-v021', 'entry-v021-reviews', 'inline-model-review',
                         'production-wave'):
                src = ROOT/'migration'/(name+'.json')
                (data/src.name).write_bytes(src.read_bytes())
            self.assertEqual(wave(), (jobs, files))
            for file, mutate in [
                ('production-wave', lambda d: d['dispatch.sml'].append('sealed_stable')),
                ('production-wave', lambda d: d['dispatch.sml'].append('unknown')),
                ('entry-v021-reviews', lambda d: d['reviews']['Entry021.foreign'].update(verdict='issue')),
                ('entry-v021-reviews', lambda d: d.update(manifest_sha256='0'*64)),
                ('inline-model-review', lambda d: d.update(term_sha256='0'*64)),
                ('inline-model-review', lambda d: d.update(implementation_gate='approved')),
            ]:
                with self.subTest(file=file):
                    path = data/(file+'.json')
                    raw = path.read_bytes()
                    obj = json.loads(raw)
                    mutate(obj)
                    path.write_text(json.dumps(obj))
                    with self.assertRaises(ValueError):
                        wave()
                    path.write_bytes(raw)

    def test_production_kernel_rejections(self):
        prefix = ('open HolKernel Parse boolLib bossLib;\n'
                  'val _ = new_theory "negative";\n'
                  'val goals = [("demo", ``!b:bool. b = b``)];\n')
        driver = (ROOT/'hol4/production/Replay.sml').read_text()
        for tactic, error in [
            ('(fn (_,t) => ([],fn _ => ASSUME t))', 'uncertified production conclusion demo'),
            ('(fn _ => ([],fn _ => TRUTH))', "alpha convert"),
            ('(simp[]); val _ = solve "demo" (simp[])', 'uncertified production conclusion demo'),
        ]:
            with self.subTest(tactic=tactic), tempfile.TemporaryDirectory() as tmp:
                src = Path(tmp)/'negativeScript.sml'
                (Path(tmp)/'buriTerm.sml').write_bytes((ROOT/'hol4/buriTerm.sml').read_bytes())
                src.write_text(prefix + driver + 'val _ = solve "demo" ' + tactic +
                               ';\nval _ = export_theory();\n')
                result = subprocess.run([ROOT/'scripts/hol4','-j1','negativeTheory.uo'],
                                        cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                                        text=True,timeout=60)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error, result.stdout)

    def test_installed_review_gate(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            for path in ('scripts/check-installed.py', 'migration/rv64-entry.json',
                         'ports/shen-jit/v021.lock.json', 'migration/entry-v021.json'):
                (base/path).parent.mkdir(parents=True, exist_ok=True)
                (base/path).write_bytes((ROOT/path).read_bytes())
            name = 'migration/installed-021.json'
            for mutation in ('drop', 'hold', 'alter'):
                record = json.loads((ROOT/name).read_bytes())
                goals = record['review']['goals']
                key = 'Installed021.installed_function'
                if mutation == 'drop':
                    del goals[key]
                elif mutation == 'hold':
                    goals[key]['verdict'] = 'hold'
                else:
                    goals[key]['term_sha256'] = '0' * 64
                (base/name).write_text(json.dumps(record))
                with self.assertRaisesRegex(SystemExit, 'review coverage|model approval'):
                    runpy.run_path(str(base/'scripts/check-installed.py'))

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
