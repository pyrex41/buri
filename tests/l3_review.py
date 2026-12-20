import copy
import importlib.util
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location('l3_review', ROOT / 'scripts/l3-review.py')
checker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(checker)


class L3ReviewTests(unittest.TestCase):
    def setUp(self):
        self.doc = json.loads((ROOT / 'migration/l3-review.json').read_text())
        self.inventory = json.loads((ROOT / 'migration/l3-021.json').read_text())

    def check(self, doc=None, inventory=None):
        import tempfile
        with tempfile.TemporaryDirectory() as temp:
            td = Path(temp)
            mp, ip = td / 'review.json', td / 'inventory.json'
            mp.write_text(json.dumps(doc if doc is not None else self.doc))
            ip.write_text(json.dumps(inventory if inventory is not None else self.inventory))
            return checker.check(mp, ip)

    def test_current_manifest(self):
        result = self.check()
        self.assertEqual(result['records'], 11)
        self.assertEqual(result['batches'], 4)
        self.assertEqual(result['inventory_reviewed'], 286)
        self.assertEqual(result['explicit_record_inventory_reviewed'], 53)
        self.assertEqual(result['batch_inventory_reviewed'], 233)
        self.assertEqual(result['post_proof_semantic_reviewed'], 223)
        self.assertEqual(result['pre_proof_reviewed'], 44)
        self.assertEqual(result['draft_reviewed'], 3)
        self.assertEqual(result['historical_goals_unchanged'], 2)
        self.assertEqual(result['historical_goals_mismatched'], 0)
        self.assertEqual(result['unattributed_inventory_goals'], 0)
        self.assertEqual(result['proof_validity'], 'NOT_EVALUATED')
        self.assertEqual(result['unattributed_status'], 'UNKNOWN')

    def test_resource_discipline_pre_proof_review_is_exact(self):
        record = next(r for r in self.doc['records']
                      if r['theory'] == 'L3VmRootResourceDiscipline021')
        self.assertEqual(record['reviewer'], 'image_advice63')
        self.assertEqual(record['review_stage'], 'pre-proof-review')
        self.assertEqual(record['binding_scope'], 'l3-021-inventory')
        self.assertEqual(len(record['goals']), 8)
        self.assertEqual(set(record['model_sha256']), {
            'hol4/l3/vmrootresourcediscipline/Header.sml',
            'hol4/l3/vmrootresourcediscipline/Contracts.sml'})

    def test_request_bridge_pre_proof_review_is_exact(self):
        record = next(r for r in self.doc['records']
                      if r['theory'] == 'L3VmRootRequestBridge021')
        self.assertEqual(record['reviewer'], 'image_advice63')
        self.assertEqual(record['review_stage'], 'pre-proof-review')
        self.assertEqual(record['binding_scope'], 'l3-021-inventory')
        self.assertEqual(len(record['goals']), 7)
        self.assertEqual(set(record['model_sha256']), {
            'hol4/l3/vmrootrequestbridge/Header.sml',
            'hol4/l3/vmrootrequestbridge/Contracts.sml'})

    def test_growth_args_pre_proof_review_is_exact(self):
        record = next(r for r in self.doc['records']
                      if r['theory'] == 'L3VmRootGrowthArgs021')
        self.assertEqual(record['reviewer'], 'image_advice63')
        self.assertEqual(record['review_stage'], 'pre-proof-review')
        self.assertEqual(record['binding_scope'], 'l3-021-inventory')
        self.assertEqual(len(record['goals']), 5)
        self.assertEqual(set(record['model_sha256']), {
            'hol4/l3/vmrootgrowthargs/Header.sml',
            'hol4/l3/vmrootgrowthargs/Contracts.sml'})

    def test_legacy_scope_is_exact_and_unextended(self):
        legacy = self.doc['legacy']['review']
        self.assertEqual(set(legacy['goals']), {
            'L3Decode021.decode_blocks', 'L3Jal021.jal_execution'})
        self.assertEqual(len(legacy['models']), 10)
        self.assertEqual(set(legacy['reviewers']), {'kt2', 'qe61a'})
        self.assertEqual(self.doc['unspecified_attribution'], 'UNKNOWN')

    def test_legacy_canonical_review_hash_rejected(self):
        doc = copy.deepcopy(self.doc)
        doc['legacy']['review']['verdict'] = 'changed'
        with self.assertRaisesRegex(ValueError, 'legacy attribution scope drift'):
            self.check(doc)

    def test_historical_unchanged_count_requires_matching_hash(self):
        inventory = copy.deepcopy(self.inventory)
        inventory['goals']['L3Decode021.decode_blocks'] = '0' * 64
        result = self.check(inventory=inventory)
        self.assertEqual(result['historical_goals_unchanged'], 1)
        self.assertEqual(result['historical_goals_mismatched'], 1)
        self.assertEqual(result['unattributed_inventory_goals'], 1)

    def test_batch_goal_set_and_model_closure_are_pinned(self):
        batches = {batch['id']: batch for batch in self.doc['batches']}
        self.assertEqual(batches['strategy63-post-proof-82']['goal_count'], 82)
        self.assertEqual(batches['strategy63-post-proof-43']['goal_count'], 43)
        self.assertEqual(batches['strategy63-post-proof-98']['goal_count'], 98)
        self.assertEqual(batches['strategy63-caller-bounds-pre-proof']['review_reference'], '46090680')
        self.assertEqual(batches['strategy63-post-proof-82']['model_closure']['closure']['file_count'], 398)
        self.assertEqual(batches['strategy63-caller-bounds-pre-proof']['model_closure']['closure']['file_count'], 401)

    def test_batch_omission_rejected(self):
        doc = copy.deepcopy(self.doc)
        doc['batches'].pop()
        with self.assertRaisesRegex(ValueError, 'batch omission'):
            self.check(doc)

    def test_batch_reviewer_or_digest_drift_rejected(self):
        doc = copy.deepcopy(self.doc)
        batch = next(b for b in doc['batches'] if b['id'] == 'strategy63-post-proof-82')
        batch['reviewer'] = 'Sol'
        with self.assertRaisesRegex(ValueError, 'reviewer drift'):
            self.check(doc)
        batch['reviewer'] = 'strategy63'
        batch['goal_set_sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'goal_set_sha256 drift'):
            self.check(doc)

    def test_batch_inventory_goal_drift_rejected(self):
        inventory = copy.deepcopy(self.inventory)
        goal = next(k for k in inventory['goals'] if k.startswith('L3VMRootFrame021.'))
        inventory['goals'][goal] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'goal set omission or digest drift'):
            self.check(inventory=inventory)

    def test_batch_model_closure_drift_rejected(self):
        doc = copy.deepcopy(self.doc)
        batch = next(b for b in doc['batches'] if b['id'] == 'strategy63-post-proof-43')
        batch['model_closure']['closure']['sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'model closure binding drift'):
            self.check(doc)

    def test_reviewer_substitution_rejected(self):
        doc = copy.deepcopy(self.doc)
        doc['records'][0]['reviewer'] = 'Sol'
        with self.assertRaisesRegex(ValueError, 'reviewer or stage drift'):
            self.check(doc)

    def test_record_omission_rejected(self):
        doc = copy.deepcopy(self.doc)
        doc['records'].pop()
        with self.assertRaisesRegex(ValueError, 'record omission'):
            self.check(doc)

    def test_goal_omission_rejected(self):
        doc = copy.deepcopy(self.doc)
        doc['records'][1]['goals'].pop()
        with self.assertRaisesRegex(ValueError, 'goal omission'):
            self.check(doc)

    def test_model_drift_rejected(self):
        doc = copy.deepcopy(self.doc)
        record = doc['records'][0]
        path = next(iter(record['model_sha256']))
        record['model_sha256'][path] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'model closure omission or drift'):
            self.check(doc)

    def test_term_or_conclusion_drift_rejected(self):
        doc = copy.deepcopy(self.doc)
        goal = doc['records'][1]['goals'][0]
        goal['typed_term_sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'typed term and conclusion binding mismatch'):
            self.check(doc)

    def test_inventory_conclusion_drift_rejected(self):
        doc = copy.deepcopy(self.doc)
        goal = doc['records'][1]['goals'][0]
        goal['conclusion_sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'typed term and conclusion binding mismatch'):
            self.check(doc)

    def test_fast_paired_digest_mutation_rejected(self):
        doc = copy.deepcopy(self.doc)
        goal = next(r for r in doc['records'] if r['theory'] == 'L3VMRootFast021')['goals'][0]
        goal['typed_term_sha256'] = '0' * 64
        goal['conclusion_sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'fast draft conclusion digest drift'):
            self.check(doc)

    def test_fast_goal_cannot_be_silently_added_to_inventory(self):
        inventory = copy.deepcopy(self.inventory)
        goal = next(r for r in self.doc['records'] if r['theory'] == 'L3VMRootFast021')['goals'][0]
        inventory['goals'][goal['id']] = goal['conclusion_sha256']
        with self.assertRaisesRegex(ValueError, 'draft goal unexpectedly entered inventory'):
            self.check(inventory=inventory)


if __name__ == '__main__':
    unittest.main()
