import json
import runpy
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
rows = runpy.run_path(str(ROOT/'scripts/declaration-queue.py'))['rows']


class QueueTests(unittest.TestCase):
    def test_source_link(self):
        result = list(rows())
        self.assertEqual({r['path'] for r in result}, {
            f['path'] for f in json.loads((ROOT/'migration/sources.json').read_text())['files']})
        self.assertTrue(all(r['proof']=='UNKNOWN' for r in result))
        typed = [r for r in result if r.get('goal')]
        self.assertTrue(all(r['name_matches_bytes'] for r in typed))
        self.assertEqual(len(typed),len(json.loads((ROOT/'migration/terms.json').read_text())))
        self.assertTrue(any(r['qualified']=='Buri.CLPortCapture.captured_guard_correct' for r in typed))
        self.assertTrue(any('recovery' in r.get('glob', {}) for r in result))

    def test_proof_definitions_are_work_items(self):
        data = ROOT/'migration'
        definitions = json.loads((data/'proof-definitions.json').read_text())
        tasks = json.loads((data/'queue.json').read_text())['tasks']
        typed = {t['source'] for t in tasks if t.get('state') == 'typed' and 'source' in t}
        found = set()
        for row in rows():
            key = row.get('qualified', '').removeprefix('Buri.')
            if key in definitions:
                self.assertEqual(definitions[key]['source'], row['path'])
                self.assertIn(row['action'], ('translate_goal', 'review_statement'))
                found.add(key)
            if row['path'] in typed and key.endswith(('_eq_dec', "_rect'")):
                self.assertIn(key, definitions)
                self.assertTrue(row.get('goal'))
        self.assertEqual(found, set(definitions))

    def test_combined_schemes(self):
        jobs = [r for r in rows() if r.get('provenance') == 'source']
        self.assertEqual({r['qualified'].split('.')[-1] for r in jobs},
                         {"K'_mut", "K_mut", "oComp_mut", "Comp_mut", "deriv_combined"})
        for row in jobs:
            self.assertTrue(row['name_matches_bytes'])
            self.assertEqual(row['lexical_kind'], 'Combined Scheme')
            self.assertEqual(row['action'], 'review_statement' if row['path'] ==
                             'rocq/JitEmitRel.v' else 'translate_goal')

    def test_jit_schedule(self):
        api = runpy.run_path(str(ROOT/'scripts/hol-queue.py'))
        selected = api['jit_rows']()
        with (ROOT/'migration/jit-818.jsonl').open() as stream:
            modules = [r for r in map(json.loads, stream) if 'object' in r]
        self.assertCountEqual([r['source'] for r in selected], [m['path'] for m in modules])
        local = {m['module'] for m in modules}
        for m in modules:
            self.assertTrue({x for x in m['referenced_modules'] if x.startswith('Buri.')} <= local)
        self.assertTrue(all(row['queries'] for row in selected))

    def test_arm_objects_remain_separate(self):
        arm = [r for r in rows() if 'arm819' in r.get('glob', {})]
        self.assertTrue(any(r['qualified'] == 'BuriArm.BuriArmAdds.chez_0014_execute'
                            and r['action'] == 'translate_goal' for r in arm))
        self.assertTrue(all(r['path'].startswith('ports/arm/') and
                            set(r['glob']) == {'arm819'} for r in arm))

    def test_islaris_variants_stay_distinct(self):
        key = 'isla.instructions.buri_chez_add.a1c.a1c'
        variants = [r for r in rows() if r.get('qualified') == key]
        self.assertEqual(len({r['path'] for r in variants}), 2)
        for r in variants:
            self.assertEqual(set(r['capture']), {'islaris819'})
            self.assertEqual(r['proof'], 'UNKNOWN')
            self.assertTrue(r['capture']['islaris819']['queries'])

    def test_orphan_goal(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work)
            (path/'proof-definitions.json').symlink_to(ROOT/'migration/proof-definitions.json')
            for snapshot in (ROOT/'migration').glob('*.jsonl'):
                (path/snapshot.name).symlink_to(snapshot)
            (path/'terms.json').write_text('{"NoSuchModule.phantom":"invalid"}')
            original = rows.__globals__['DATA']
            try:
                rows.__globals__['DATA'] = path
                with self.assertRaisesRegex(ValueError,'orphan'):
                    list(rows())
            finally:
                rows.__globals__['DATA'] = original


if __name__=='__main__':
    unittest.main()
