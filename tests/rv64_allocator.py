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
ERRNO_ARTIFACT = ROOT / 'migration/rv64-errno.json'


class Rv64AllocatorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = ELF.read_bytes()
        cls.artifact = json.loads(ARTIFACT.read_text())

    def test_artifact_matches_pinned_binary(self):
        self.assertTrue(allocator.validate(self.artifact, self.raw))
        self.assertEqual(self.artifact['execution'], 'UNKNOWN')
        self.assertEqual([x['name'] for x in self.artifact['symbols']], list(allocator.SYMBOLS))

    def test_default_allocator_artifact_is_unchanged(self):
        self.assertEqual(allocator.extract(self.raw), json.loads(ARTIFACT.read_text()))
        self.assertEqual([x['name'] for x in allocator.extract(self.raw)['symbols']],
                         ['realloc', '__libc_realloc', '__libc_malloc_impl'])

    def test_errno_location_is_extracted_from_locked_elf(self):
        artifact = json.loads(ERRNO_ARTIFACT.read_text())
        self.assertTrue(allocator.validate(artifact, self.raw, ('__errno_location',)))
        self.assertEqual(len(artifact['symbols']), 1)
        symbol, = artifact['symbols']
        self.assertEqual(symbol['name'], '__errno_location')
        self.assertEqual(symbol['address'], 0x4caa6)
        self.assertGreater(symbol['size'], 0)
        self.assertEqual(len(bytes.fromhex(symbol['data'])), symbol['size'])
        self.assertEqual(symbol['data_sha256'], allocator.digest(bytes.fromhex(symbol['data'])))

    def test_errno_artifact_mutations_rejected(self):
        artifact = json.loads(ERRNO_ARTIFACT.read_text())
        symbol = artifact['symbols'][0]
        for field, value in [('address', symbol['address'] + 2), ('name', 'realloc'),
                             ('data', '00' * symbol['size']), ('data_sha256', '0' * 64),
                             ('file_offset', symbol['file_offset'] + 2)]:
            changed = copy.deepcopy(artifact)
            changed['symbols'][0][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'artifact bytes'):
                allocator.validate(changed, self.raw, ('__errno_location',))
        artifact['symbols'].append(copy.deepcopy(symbol))
        with self.assertRaisesRegex(ValueError, 'artifact bytes'):
            allocator.validate(artifact, self.raw, ('__errno_location',))

    def test_symbol_selection_rejects_empty_unknown_and_duplicate(self):
        for selection in ((), ('missing-symbol',), ('__errno_location', '__errno_location')):
            with self.assertRaises(ValueError):
                allocator.extract(self.raw, selection)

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
