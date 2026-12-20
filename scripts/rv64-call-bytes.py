"""Extract inert function bytes from the one locked RV64 executable."""
import hashlib
import json
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]


def extract(path, *, dispatch=False, overflow_message=False):
    if dispatch and overflow_message:
        raise ValueError("choose one byte projection")
    lock = json.loads((ROOT / 'ports/shen-jit/v021.lock.json').read_bytes())
    with path.open('rb') as stream:
        raw = stream.read(16 * 1024 * 1024 + 1)
    digest = hashlib.sha256(raw).hexdigest()
    if len(raw) > 16 * 1024 * 1024 or digest != lock['binary_sha256']:
        raise ValueError('expected locked v0.21 RV64 ELF')

    def unpack(fmt, pos):
        return struct.unpack_from('<' + fmt, raw, pos)

    ph, sh = unpack('QQ', 32)
    ps, pn, ss, sn = unpack('HHHH', 54)
    if (raw[:7] != b'\x7fELF\x02\x01\x01' or unpack('HH', 16) != (2, 243)
            or (ps, ss) != (56, 64)):
        raise ValueError('expected little-endian RV64 executable')
    segments = [unpack('IIQQQQQQ', ph + i * ps) for i in range(pn)]
    sections = [unpack('IIQQQQIIQQ', sh + i * ss) for i in range(sn)]
    functions = {}
    for table in sections:
        if table[1] != 2:
            continue
        strings = sections[table[6]]
        if strings[1] != 3 or table[9] != 24:
            raise ValueError('unexpected symbol format')
        for pos in range(table[4], table[4] + table[5], 24):
            name, info, _, index, addr, size = unpack('IBBHQQ', pos)
            start = strings[4] + name
            label = raw[start:raw.index(b'\0', start, strings[4] + strings[5])]
            if label not in (b'sj_primitive', b'run_primitive'):
                continue
            key = label.decode('ascii')
            if key in functions or info & 15 != 2 or not 0 < index < sn or not size:
                raise ValueError('unexpected function symbol ' + key)
            matches = [off + addr - va for kind, flags, off, va, _, length, _, _ in segments
                       if kind == 1 and flags & 1 and va <= addr and addr + size <= va + length]
            if len(matches) != 1 or matches[0] + size > len(raw):
                raise ValueError('ambiguous or missing executable bytes for ' + key)
            offset = matches[0]
            functions[key] = dict(address=hex(addr), file_offset=offset, size=size,
                                  data=raw[offset:offset + size].hex())
    if 'sj_primitive' not in functions:
        raise ValueError('missing sj_primitive')
    if dispatch or overflow_message:
        # AUIPC at 0x1daa0 followed by ADDI -0x500 selects this base.
        # Record raw words only. The RV64 model must establish their meaning.
        # At 0x1f752 AUIPC and ADDI instead form the C string pointer.
        addr, size, kind = ((0x5d5a0, 149 * 4, 'elf_jump_table_bytes') if dispatch else
                            (0x5940a, 17, 'elf_overflow_message_bytes'))
        matches = [offset + addr - va for tag, flags, offset, va, _, n, _, _ in segments
                   if tag == 1 and flags & 4 and va <= addr and addr + size <= va + n
                   and offset + n <= len(raw)]
        if len(matches) != 1:
            raise ValueError('ambiguous or missing file-backed data')
        offset = matches[0]
        return dict(kind=kind, revision=lock['commit'], binary_sha256=digest,
                    execution='UNKNOWN', address=hex(addr), file_offset=offset, size=size,
                    data=raw[offset:offset + size].hex())
    return dict(kind='elf_bytes', revision=lock['commit'], binary_sha256=digest,
                execution='UNKNOWN', functions=functions)


if __name__ == '__main__':
    dispatch = sys.argv[1:2] == ['--dispatch-table']
    message = sys.argv[1:2] == ['--overflow-message']
    if len(sys.argv) != (3 if dispatch or message else 2):
        sys.exit('usage: rv64-call-bytes.py [--dispatch-table|--overflow-message] ELF')
    print(json.dumps(extract(Path(sys.argv[-1]), dispatch=dispatch, overflow_message=message),
                     indent=2, sort_keys=True))
