#!/usr/bin/env python3
import json
import functools
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / 'scripts' / 'source-declarations.py'


class SourceDeclarationInventoryTest(unittest.TestCase):
    @staticmethod
    @functools.lru_cache()
    def run_scan():
        proc = subprocess.run([sys.executable, str(SCRIPT), '--json'], cwd=ROOT,
                              check=True, capture_output=True, text=True)
        return json.loads(proc.stdout)
    def test_is_explicitly_provisional_and_complete(self):
        result = self.run_scan()
        self.assertEqual(result['schema'], 'buri-source-declarations-1')
        self.assertEqual(result['status'], 'source_scan')
        self.assertIn('lexical only', result['evidence'])
        self.assertGreater(len(result['files']), 200)
        self.assertTrue(all(f['declarations'] for f in result['files']))

    def test_records_stable_locations_scopes_and_evidence(self):
        result = self.run_scan()
        rows = [row for f in result['files'] for row in f['declarations']]
        self.assertTrue(rows)
        for row in rows:
            self.assertLess(row['char_start'], row['char_end_exclusive'])
            self.assertLess(row['byte_start'], row['byte_end_exclusive'])
            self.assertGreater(row['line'], 0)
            self.assertIsInstance(row['scope'], list)
            self.assertIn('evidence_kind', row)
            self.assertIn('proof_status', row)

    def test_assumptions_and_propositions_are_distinguished(self):
        result = self.run_scan()
        rows = [row for f in result['files'] for row in f['declarations']]
        assumptions = [r for r in rows if r['evidence_kind'] == 'assumption-declaration']
        props = [r for r in rows if r['evidence_kind'] == 'proposition-source']
        self.assertTrue(assumptions)
        self.assertTrue(props)
        self.assertTrue(all(r['proof_status'] == 'UNKNOWN' for r in props))

    def test_module_aliases_and_import_exports_are_retained(self):
        result = self.run_scan()
        rows = [row for f in result['files'] for row in f['declarations']]
        modules = [r for r in rows if r['kind'] == 'Module' and r['alias']]
        self.assertTrue(modules)
        for row in modules:
            self.assertNotIn(row["label"], row["scope"])
        self.assertTrue(any(r['label'] == 'O' and r['alias'].endswith('EqualityInductionOracle')
                            for r in modules))
        imports = [r for r in rows if r['kind'] in {'Import', 'Export'}]
        self.assertTrue(imports)
        self.assertTrue(all(r['label'] for r in imports))


if __name__ == '__main__':
    unittest.main()
