import copy
import importlib.util
import json
import os
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location('rv64_allocator', ROOT / 'scripts/rv64-allocator.py')
allocator = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(allocator)
ELF = Path(os.environ.get('RV64_ELF', ROOT / '_build/rv64-v021/shen-jit'))
ARTIFACT = ROOT / 'migration/rv64-allocator.json'


class Rv64AllocatorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = ELF.read_bytes()
        cls.artifact = json.loads(ARTIFACT.read_text())

    def test_artifact_matches_pinned_binary(self):
        self.assertTrue(allocator.validate(self.artifact, self.raw))
        self.assertEqual(self.artifact['execution'], 'UNKNOWN')
        self.assertEqual([x['name'] for x in self.artifact['symbols']], list(allocator.SYMBOLS))

    def test_mutated_release_rejected(self):
        changed = copy.deepcopy(self.artifact)
        changed['release'] = 'v0.22'
        with self.assertRaisesRegex(ValueError, 'wrong release or revision'):
            allocator.validate(changed, self.raw)

    def test_mutated_revision_rejected(self):
        changed = copy.deepcopy(self.artifact)
        changed['revision'] = '0' * 40
        with self.assertRaisesRegex(ValueError, 'wrong release or revision'):
            allocator.validate(changed, self.raw)

    def test_wrong_binary_rejected(self):
        raw = bytearray(self.raw)
        raw[-1] ^= 1
        with self.assertRaisesRegex(ValueError, 'wrong locked executable'):
            allocator.validate(self.artifact, bytes(raw))

    def test_symbol_bytes_rejected(self):
        changed = copy.deepcopy(self.artifact)
        changed['symbols'][0]['data'] = '00' * changed['symbols'][0]['size']
        with self.assertRaisesRegex(ValueError, 'artifact bytes, symbol metadata'):
            allocator.validate(changed, self.raw)

    def test_false_execution_claim_rejected(self):
        changed = copy.deepcopy(self.artifact)
        changed['execution'] = 'OBSERVED'
        with self.assertRaisesRegex(ValueError, 'execution claim drift'):
            allocator.validate(changed, self.raw)

    def test_bool_integer_metadata_cannot_compare_equal(self):
        changed = copy.deepcopy(self.artifact)
        changed['symbols'][0]['size'] = True
        with self.assertRaisesRegex(ValueError, 'artifact bytes, symbol metadata'):
            allocator.validate(changed, self.raw)


if __name__ == '__main__':
    unittest.main()
