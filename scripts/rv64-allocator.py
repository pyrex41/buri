"""Package pinned RV64 allocator-related ELF symbols as inert bytes."""
import hashlib
import json
import os
from pathlib import Path
import struct

LOCK = {
    'release': 'v0.21',
    'revision': '264d552e81bbd81e7005620435379cd84c62cadd',
    'binary_sha256': '7756feec9110d103e0c5eff7630148c85be5c3fac4d72d3052f5082d226dcb1b',
}
SYMBOLS = ('realloc', '__libc_realloc', '__libc_malloc_impl')
OPTIONAL_SYMBOLS = ('__errno_location',)
KNOWN_SYMBOLS = SYMBOLS + OPTIONAL_SYMBOLS
ROOT = Path(__file__).resolve().parents[1]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def extract(raw, symbols=SYMBOLS):
    require(type(symbols) in (tuple, list) and len(symbols) > 0,
            'symbol selection must be a nonempty tuple or list')
    require(all(type(name) is str and name in KNOWN_SYMBOLS for name in symbols),
            'unknown selected ELF symbol')
    require(len(set(symbols)) == len(symbols), 'duplicate selected ELF symbol')
    require(digest(raw) == LOCK['binary_sha256'], 'wrong locked executable')
    require(raw[:7] == b'\x7fELF\x02\x01\x01', 'expected ELF64 little-endian')
    require(struct.unpack_from('<HH', raw, 16) == (2, 243), 'expected RV64 executable')
    phoff, shoff = struct.unpack_from('<QQ', raw, 32)
    phentsize, phnum, shentsize, shnum, shstrndx = struct.unpack_from('<HHHHH', raw, 54)
    require(phentsize == 56 and shentsize == 64 and 0 < phnum < 256 and 0 < shnum < 4096,
            'unexpected ELF table layout')
    require(phoff + phentsize * phnum <= len(raw) and shoff + shentsize * shnum <= len(raw),
            'ELF tables outside executable')

    loads = []
    for i in range(phnum):
        p_type, flags, offset, vaddr, _, filesz, memsz, _ = struct.unpack_from(
            '<IIQQQQQQ', raw, phoff + i * phentsize)
        if p_type == 1 and flags & 1:
            require(filesz <= memsz and offset + filesz <= len(raw), 'invalid executable load segment')
            loads.append(dict(offset=offset, vaddr=vaddr, filesz=filesz, memsz=memsz, flags=flags))

    sections = [struct.unpack_from('<IIQQQQIIQQ', raw, shoff + i * shentsize)
                for i in range(shnum)]
    candidates = {name: [] for name in symbols}
    for section in sections:
        if section[1] not in (2, 11):  # SHT_SYMTAB or SHT_DYNSYM
            continue
        strings = sections[section[6]]
        require(strings[1] == 3 and section[9] == 24 and section[5] % 24 == 0
                and section[4] + section[5] <= len(raw)
                and strings[4] + strings[5] <= len(raw), 'invalid symbol/string table')
        for pos in range(section[4], section[4] + section[5], 24):
            name_offset, info, _, shndx, address, size = struct.unpack_from('<IBBHQQ', raw, pos)
            if shndx == 0 or name_offset >= strings[5]:
                continue
            start = strings[4] + name_offset
            end = raw.find(b'\0', start, strings[4] + strings[5])
            require(end >= 0, 'unterminated ELF symbol name')
            name = raw[start:end].decode('ascii', errors='strict')
            if name in candidates:
                candidates[name].append((address, size, info & 15))

    result = []
    for name in symbols:
        rows = candidates[name]
        unique = {(addr, size): typ for addr, size, typ in rows}
        require(len(unique) == 1, 'missing, duplicate, or inconsistent symbol: ' + name)
        (address, size), symbol_type = next(iter(unique.items()))
        require(size > 0 and symbol_type == 2, 'expected full function symbol: ' + name)
        mappings = [seg for seg in loads if seg['vaddr'] <= address
                    and address + size <= seg['vaddr'] + seg['filesz']]
        require(len(mappings) == 1, 'ambiguous or unmapped symbol: ' + name)
        segment = mappings[0]
        file_offset = segment['offset'] + address - segment['vaddr']
        data = raw[file_offset:file_offset + size]
        require(len(data) == size, 'truncated symbol: ' + name)
        result.append(dict(name=name, address=address, size=size, file_offset=file_offset,
                           load_mapping=segment, data=data.hex(), data_sha256=digest(data)))

    return dict(kind='elf_symbol_bytes', execution='UNKNOWN', release=LOCK['release'],
                revision=LOCK['revision'], binary_sha256=LOCK['binary_sha256'], symbols=result)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode('utf-8')


def validate(artifact, raw, symbols=SYMBOLS):
    require(type(artifact) is dict, 'artifact must be a JSON object')
    require(artifact.get('kind') == 'elf_symbol_bytes', 'artifact kind mismatch')
    require(type(artifact.get('execution')) is str and artifact.get('execution') == 'UNKNOWN',
            'execution claim drift')
    require(type(artifact.get('release')) is str and type(artifact.get('revision')) is str
            and artifact.get('release') == LOCK['release'] and artifact.get('revision') == LOCK['revision'],
            'wrong release or revision')
    expected = extract(raw, symbols)
    require(canonical(artifact) == canonical(expected),
            'artifact bytes, symbol metadata, or ELF mapping drift')
    return True


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    default_elf = ROOT / '_build/rv64-v021/shen-jit'
    parser.add_argument('elf', nargs='?', type=Path,
                        default=Path(os.environ.get('RV64_ELF', default_elf)))
    parser.add_argument('--output', type=Path)
    parser.add_argument('--symbols', nargs='+', choices=KNOWN_SYMBOLS,
                        help='explicit symbol set; defaults to the legacy allocator symbols')
    parser.add_argument('--check', type=Path, help='validate an existing JSON artifact')
    args = parser.parse_args()
    raw = args.elf.read_bytes()
    selected = tuple(args.symbols) if args.symbols is not None else SYMBOLS
    artifact = extract(raw, selected)
    if args.check:
        validate(json.loads(args.check.read_text()), raw, selected)
        print('allocator symbol artifact matches pinned ELF')
    else:
        encoded = json.dumps(artifact, indent=2, sort_keys=True) + '\n'
        if args.output:
            args.output.write_text(encoded)
        else:
            print(encoded, end='')


if __name__ == '__main__':
    main()
