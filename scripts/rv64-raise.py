"""Package exception handling functions from the pinned RV64 ELF as inert data."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

ROOT = Path(__file__).resolve().parents[1]


# Symbol table entries 18652 (LOCAL FUNC) and 117144 (GLOBAL FUNC).
FUNCTIONS = {'raise_with': (0x1c500, 278), 'vm_root': (0x110c0, 148)}


def extract(path, symbol='raise_with'):
    lock = json.loads((ROOT/'ports/shen-jit/v021.lock.json').read_bytes())
    with path.open('rb') as stream:
        raw = stream.read(16 * 1024 * 1024 + 1)
    if hashlib.sha256(raw).hexdigest() != lock['binary_sha256']:
        raise ValueError('expected locked Shen-JIT v0.21 RV64 executable')
    address, size = FUNCTIONS[symbol]
    ph = struct.unpack_from('<Q', raw, 32)[0]
    stride, count = struct.unpack_from('<HH', raw, 54)
    candidates = []
    for i in range(count):
        kind, flags, offset, base, _, length, _, _ = struct.unpack_from('<IIQQQQQQ', raw, ph + i*stride)
        if (kind == 1 and flags & 1 and base <= address and address + size <= base + length
                and offset + length <= len(raw)):
            candidates.append(offset + address - base)
    if len(candidates) != 1:
        raise ValueError('expected exactly one file-backed executable segment')
    start, = candidates
    return dict(kind='elf_bytes', execution='UNKNOWN', revision=lock['commit'],
                binary_sha256=lock['binary_sha256'], symbol=symbol,
                address=hex(address), size=size, file_offset=start, data=raw[start:start+size].hex())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    parser.add_argument('--symbol', choices=FUNCTIONS, default='raise_with')
    args = parser.parse_args()
    print(json.dumps(extract(args.elf, args.symbol), sort_keys=True, indent=2))
