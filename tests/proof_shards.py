import copy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
api = runpy.run_path(str(ROOT/'scripts/proof-shards.py'))
apply = api['apply_notes']


class ShardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.jobs = api['inventory']()
        cls.notes = [json.loads(p.read_text()) for p in sorted((ROOT/'migration/work').glob('*.json'))]

    def test_partition(self):
        order = apply(copy.deepcopy(self.jobs), self.notes)
        parts = [[k for k in order if api['shard'](k,13)==i] for i in range(13)]
        self.assertCountEqual(sum(parts,[]),self.jobs.keys())
        self.assertEqual(sum(bool(j['term_sha256']) for j in self.jobs.values()),
                         len(json.loads((ROOT/'migration/terms.json').read_text())))
        self.assertTrue(all(j['proof']=='UNKNOWN' and j['proof_gate']=='blocked_pending_G1'
                            for j in self.jobs.values()))

    def setUp(self):
        self.a,self.b = copy.deepcopy([n for n in self.notes if n['id'] in {
            'Buri.Arithmetic.compiler_continuation','Buri.ByteDomain.ByteDomain.calls_bounded'}])
        self.pair = {n['id']:copy.deepcopy(self.jobs[n['id']]) for n in (self.a,self.b)}

    def test_bad_records(self):
        for extra in [dict(state='proved'),dict(binding='stale'),dict(proof='accepted'),
                      dict(needs=['missing']),dict(needs=[self.a['id']])]:
            with self.assertRaises(ValueError):
                apply(copy.deepcopy(self.pair),[dict(self.a,**extra)])
        with self.assertRaises(ValueError):
            apply(copy.deepcopy(self.pair),[self.a,self.a])
        self.a['resources'][0]['sha256']='0'*64
        with self.assertRaises(ValueError):
            apply(self.pair,[self.a])

    def test_dependency(self):
        self.a['needs']=[self.b['id']]
        order=apply(copy.deepcopy(self.pair),[self.a,self.b])
        self.assertEqual(order,[self.b['id'],self.a['id']])
        self.b['needs']=[self.a['id']]
        with self.assertRaises(ValueError):
            apply(self.pair,[self.a,self.b])

    def test_external_is_inert(self):
        self.a.update(state='candidate',attempts=['Needs review'],
                      resources=[dict(kind='plan',locator='archive:unavailable',sha256='1'*64)])
        apply(self.pair,[self.a])
        self.assertEqual(self.pair[self.a['id']]['proof'],'UNKNOWN')


if __name__=='__main__':
    unittest.main()
