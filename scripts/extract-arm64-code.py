#!/usr/bin/env python3
"""Extract ARM64 __TEXT,__text (Mach-O) or .text (ELF64) section metadata and SHA-256.

Stdlib-only helper for checking native ARM64 code sections against expected digests.
"""

import argparse
import hashlib
import json
import struct
import sys

# Mach-O 64-bit constants
MH_MAGIC_64 = 0xFEEDFACF
MH_CIGAM_64 = 0xCFFAEDFE
CPU_TYPE_ARM64 = 0x0100000C
LC_SEGMENT_64 = 0x19
MACH_HEADER_64_SIZE = 32
SEGMENT_COMMAND_64_SIZE = 72
SECTION_64_SIZE = 80

# ELF64 constants
ELF_MAGIC = b"\x7fELF"
ELFCLASS64 = 2
ELFDATA2LSB = 1
ELFDATA2MSB = 2
EM_AARCH64 = 183
SHT_NOBITS = 8


def _parse_macho64(data: bytes) -> dict:
    if len(data) < MACH_HEADER_64_SIZE:
        raise ValueError("truncated Mach-O 64-bit header")
    magic_le = struct.unpack_from("<I", data, 0)[0]
    if magic_le == MH_MAGIC_64:
        endian = "<"
    elif magic_le == MH_CIGAM_64:
        endian = ">"
    else:
        raise ValueError(f"unsupported Mach-O magic: 0x{magic_le:08x}")

    _magic, cputype, _cpusubtype, _filetype, ncmds, sizeofcmds, _flags, _reserved = (
        struct.unpack_from(endian + "IIIIIIII", data, 0)
    )
    if cputype != CPU_TYPE_ARM64:
        raise ValueError(f"expected ARM64 Mach-O (cputype 0x{CPU_TYPE_ARM64:x}), got 0x{cputype:x}")

    cmds_end = MACH_HEADER_64_SIZE + sizeofcmds
    if cmds_end > len(data):
        raise ValueError("Mach-O load commands extend past end of file")

    off = MACH_HEADER_64_SIZE
    for _ in range(ncmds):
        if off + 8 > cmds_end:
            raise ValueError("truncated Mach-O load command header")
        cmd, cmdsize = struct.unpack_from(endian + "II", data, off)
        if cmdsize < 8 or off + cmdsize > cmds_end:
            raise ValueError("invalid Mach-O load command size")
        if cmd == LC_SEGMENT_64:
            if cmdsize < SEGMENT_COMMAND_64_SIZE:
                raise ValueError("truncated LC_SEGMENT_64 command")
            _cmd, _csz, segname_raw, _vmaddr, _vmsize, _fileoff, _filesize, _maxp, _initp, nsects, _sflags = (
                struct.unpack_from(endian + "II16sQQQQIIII", data, off)
            )
            segname = segname_raw.split(b"\x00", 1)[0].decode("ascii", errors="replace")
            sect_off = off + SEGMENT_COMMAND_64_SIZE
            if sect_off + nsects * SECTION_64_SIZE > off + cmdsize:
                raise ValueError("Mach-O section_64 table exceeds LC_SEGMENT_64 size")
            for i in range(nsects):
                so = sect_off + i * SECTION_64_SIZE
                sectname_raw, s_segname_raw, _addr, size, file_offset = struct.unpack_from(
                    endian + "16s16sQQI", data, so
                )
                sectname = sectname_raw.split(b"\x00", 1)[0].decode("ascii", errors="replace")
                s_segname = s_segname_raw.split(b"\x00", 1)[0].decode("ascii", errors="replace")
                if segname == "__TEXT" and s_segname == "__TEXT" and sectname == "__text":
                    if file_offset + size > len(data):
                        raise ValueError("__TEXT,__text extends past end of file")
                    if size % 4 != 0:
                        raise ValueError(f"__TEXT,__text size {size} is not a multiple of 4 bytes")
                    text = data[file_offset : file_offset + size]
                    return {
                        "format": "macho64-arm64",
                        "text_offset": file_offset,
                        "text_size": size,
                        "word_count": size // 4,
                        "text_sha256": hashlib.sha256(text).hexdigest(),
                    }
        off += cmdsize

    raise ValueError("Mach-O __TEXT,__text section not found")


def _parse_elf64(data: bytes) -> dict:
    if len(data) < 64:
        raise ValueError("truncated ELF64 header")
    if data[:4] != ELF_MAGIC:
        raise ValueError("invalid ELF magic")
    ei_class = data[4]
    ei_data = data[5]
    if ei_class != ELFCLASS64:
        raise ValueError(f"expected ELF64 (class 2), got {ei_class}")
    if ei_data == ELFDATA2LSB:
        endian = "<"
    elif ei_data == ELFDATA2MSB:
        endian = ">"
    else:
        raise ValueError(f"unsupported ELF endianness: {ei_data}")

    _e_type, e_machine, _e_version, _e_entry, _e_phoff, e_shoff, _e_flags, _e_ehsize, _e_phentsize, _e_phnum, e_shentsize, e_shnum, e_shstrndx = (
        struct.unpack_from(endian + "HHIQQQIHHHHHH", data, 16)
    )
    if e_machine != EM_AARCH64:
        raise ValueError(f"expected AArch64 ELF (e_machine {EM_AARCH64}), got {e_machine}")
    if e_shentsize < 64 or e_shnum == 0:
        raise ValueError("ELF64 has no usable section header table")
    if e_shoff + e_shnum * e_shentsize > len(data):
        raise ValueError("ELF64 section header table extends past end of file")
    if e_shstrndx >= e_shnum:
        raise ValueError("ELF64 e_shstrndx out of range")

    def read_shdr(idx: int) -> tuple:
        return struct.unpack_from(endian + "IIQQQQIIQQ", data, e_shoff + idx * e_shentsize)

    shstr_hdr = read_shdr(e_shstrndx)
    shstr_off, shstr_size = shstr_hdr[4], shstr_hdr[5]
    if shstr_off + shstr_size > len(data):
        raise ValueError("ELF64 .shstrtab extends past end of file")
    shstrtab = data[shstr_off : shstr_off + shstr_size]

    for idx in range(e_shnum):
        sh_name, sh_type, _sh_flags, _sh_addr, sh_offset, sh_size, _link, _info, _align, _entsize = read_shdr(idx)
        if sh_name >= len(shstrtab):
            continue
        end = shstrtab.find(b"\x00", sh_name)
        name = (shstrtab[sh_name:end] if end != -1 else shstrtab[sh_name:]).decode("ascii", errors="replace")
        if name == ".text":
            if sh_type == SHT_NOBITS:
                raise ValueError("ELF64 .text section is SHT_NOBITS")
            if sh_offset + sh_size > len(data):
                raise ValueError("ELF64 .text extends past end of file")
            if sh_size % 4 != 0:
                raise ValueError(f"ELF64 .text size {sh_size} is not a multiple of 4 bytes")
            text = data[sh_offset : sh_offset + sh_size]
            return {
                "format": "elf64-aarch64",
                "text_offset": sh_offset,
                "text_size": sh_size,
                "word_count": sh_size // 4,
                "text_sha256": hashlib.sha256(text).hexdigest(),
            }

    raise ValueError("ELF64 .text section not found")


def extract_arm64_text(data: bytes) -> dict:
    if len(data) < 4:
        raise ValueError("file is too short to be a Mach-O or ELF64 binary")
    if data[:4] == ELF_MAGIC:
        return _parse_elf64(data)
    magic_le = struct.unpack_from("<I", data, 0)[0]
    if magic_le in (MH_MAGIC_64, MH_CIGAM_64):
        return _parse_macho64(data)
    raise ValueError(f"unrecognized binary format magic: 0x{magic_le:08x}")




LC_SYMTAB = 0x2
NLIST_64_SIZE = 16
SHT_SYMTAB = 2
SHT_DYNSYM = 11
ELF64_SYM_SIZE = 24


def _macho64_symbols(data: bytes) -> tuple[str, int, int, int, list[tuple[str, int]]]:
    magic_le = struct.unpack_from("<I", data, 0)[0]
    endian = "<" if magic_le == MH_MAGIC_64 else ">"
    _m, cputype, _cs, _ft, ncmds, sizeofcmds, _fl, _r = struct.unpack_from(endian + "IIIIIIII", data, 0)
    if cputype != CPU_TYPE_ARM64:
        raise ValueError(f"expected ARM64 Mach-O, got 0x{cputype:x}")
    cmds_end = MACH_HEADER_64_SIZE + sizeofcmds
    off = MACH_HEADER_64_SIZE
    text_addr = text_size = text_off = None
    symoff = nsyms = stroff = strsize = 0
    for _ in range(ncmds):
        cmd, cmdsize = struct.unpack_from(endian + "II", data, off)
        if cmd == LC_SEGMENT_64:
            _c, _s, segname_raw, _va, _vs, _fo, _fs, _mp, _ip, nsects, _sf = struct.unpack_from(
                endian + "II16sQQQQIIII", data, off
            )
            segname = segname_raw.split(b"\x00", 1)[0].decode("ascii", errors="replace")
            sect_off = off + SEGMENT_COMMAND_64_SIZE
            for i in range(nsects):
                so = sect_off + i * SECTION_64_SIZE
                sn_r, ssn_r, addr, size, foff = struct.unpack_from(endian + "16s16sQQI", data, so)
                sn = sn_r.split(b"\x00", 1)[0].decode("ascii", errors="replace")
                ssn = ssn_r.split(b"\x00", 1)[0].decode("ascii", errors="replace")
                if segname == "__TEXT" and ssn == "__TEXT" and sn == "__text":
                    text_addr, text_size, text_off = addr, size, foff
        elif cmd == LC_SYMTAB:
            _c, _s, symoff, nsyms, stroff, strsize = struct.unpack_from(endian + "IIIIII", data, off)
        off += cmdsize
    if text_addr is None:
        raise ValueError("Mach-O __TEXT,__text section not found")
    syms = []
    for i in range(nsyms):
        no = symoff + i * NLIST_64_SIZE
        n_strx, n_type, n_sect, _n_desc, n_value = struct.unpack_from(endian + "IBBHQ", data, no)
        if n_sect == 0 or (n_type & 0xE0) != 0:
            continue
        if n_strx >= strsize:
            continue
        end = data.find(b"\x00", stroff + n_strx, stroff + strsize)
        if end == -1:
            continue
        name = data[stroff + n_strx:end].decode("ascii", errors="replace")
        if text_addr <= n_value < text_addr + text_size:
            syms.append((name, n_value))
    syms.sort(key=lambda kv: kv[1])
    return endian, text_addr, text_size, text_off, syms


def _elf64_symbols(data: bytes) -> tuple[str, int, int, int, list[tuple[str, int]]]:
    endian = "<" if data[5] == ELFDATA2LSB else ">"
    e_shoff = struct.unpack_from(endian + "Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(endian + "HHH", data, 58)
    sections = []
    for i in range(e_shnum):
        so = e_shoff + i * e_shentsize
        sh_name, sh_type, _fl, sh_addr, sh_offset, sh_size, sh_link, _in, _al, sh_entsize = (
            struct.unpack_from(endian + "IIQQQQIIQQ", data, so)
        )
        sections.append((sh_name, sh_type, sh_addr, sh_offset, sh_size, sh_link, sh_entsize))
    shstr_off = sections[e_shstrndx][3]
    text_addr = text_size = text_off = None
    for sh_name, sh_type, sh_addr, sh_offset, sh_size, _l, _e in sections:
        end = data.find(b"\x00", shstr_off + sh_name)
        name = data[shstr_off + sh_name:end].decode("ascii", errors="replace")
        if name == ".text" and sh_type != SHT_NOBITS:
            text_addr, text_size, text_off = sh_addr, sh_size, sh_offset
            break
    if text_addr is None:
        raise ValueError("ELF64 .text section not found")
    syms = []
    for _sn, sh_type, _sa, sh_offset, sh_size, sh_link, sh_entsize in sections:
        if sh_type not in (SHT_SYMTAB, SHT_DYNSYM):
            continue
        entsize = sh_entsize or ELF64_SYM_SIZE
        str_off = sections[sh_link][3]
        for o in range(sh_offset, sh_offset + sh_size, entsize):
            st_name, st_info, _ot, st_shndx, st_value, st_size = struct.unpack_from(endian + "IBBHQQ", data, o)
            if st_shndx == 0 or st_name == 0:
                continue
            if text_addr <= st_value < text_addr + text_size:
                end = data.find(b"\x00", str_off + st_name)
                name = data[str_off + st_name:end].decode("ascii", errors="replace")
                syms.append((name, st_value))
    syms.sort(key=lambda kv: kv[1])
    return endian, text_addr, text_size, text_off, syms


def extract_symbol_words(data: bytes, symbol: str) -> dict:
    if data[:4] == ELF_MAGIC:
        endian, text_addr, text_size, text_off, syms = _elf64_symbols(data)
        candidates = [symbol]
    else:
        endian, text_addr, text_size, text_off, syms = _macho64_symbols(data)
        candidates = [symbol] if symbol.startswith("_") else [f"_{symbol}", symbol]
    matched_idx = None
    for cand in candidates:
        for i, (nm, _addr) in enumerate(syms):
            if nm == cand:
                matched_idx = i
                break
        if matched_idx is not None:
            break
    if matched_idx is None:
        avail = [nm for nm, _ in syms]
        raise ValueError(f"symbol {symbol!r} not found in text section (available: {avail})")
    sym_name, start_addr = syms[matched_idx]
    end_addr = text_addr + text_size
    for _nm, addr in syms[matched_idx + 1:]:
        if addr > start_addr:
            end_addr = addr
            break
    rel_start = start_addr - text_addr
    rel_end = end_addr - text_addr
    if (rel_end - rel_start) % 4 != 0:
        raise ValueError(f"symbol {sym_name!r} byte length is not a multiple of 4")
    raw = data[text_off + rel_start:text_off + rel_end]
    words = [struct.unpack_from(endian + "I", raw, off)[0] for off in range(0, len(raw), 4)]
    text_bytes = data[text_off:text_off + text_size]
    return {
        "symbol": sym_name,
        "text_sha256": hashlib.sha256(text_bytes).hexdigest(),
        "sym_sha256": hashlib.sha256(raw).hexdigest(),
        "vaddr": f"0x{start_addr:x}",
        "byte_count": len(raw),
        "word_count": len(words),
        "words": [f"0x{w:08x}" for w in words],
    }


def format_arm64_sexp(sym_info: dict) -> str:
    words_str = " ".join(f'"{w}"' for w in sym_info["words"])
    return (
        f'(arm64-symbol "{sym_info["symbol"]}"\n'
        f'  (text-sha256 "{sym_info["text_sha256"]}")\n'
        f'  (sym-sha256 "{sym_info["sym_sha256"]}")\n'
        f'  (vaddr "{sym_info["vaddr"]}")\n'
        f'  (words {words_str}))\n'
    )

def main() -> int:
    parser = argparse.ArgumentParser(
        description="Inspect an ARM64 Mach-O or ELF64 binary and report its text section SHA-256."
    )
    parser.add_argument("binary", help="Path to ARM64 Mach-O executable/dylib or ELF64 binary")
    parser.add_argument(
        "--verify-sha256",
        dest="verify_sha256",
        help="Expected SHA-256 hex digest of the extracted text section",
    )
    parser.add_argument(
        "--symbol",
        dest="symbol",
        help="Extract exact word32 instructions for a named function symbol",
    )
    parser.add_argument(
        "--emit-sexp",
        dest="emit_sexp",
        help="Write extracted symbol words as an S-expression (.arm64.kl) file",
    )
    args = parser.parse_args()

    try:
        with open(args.binary, "rb") as fh:
            data = fh.read()
        info = extract_arm64_text(data)
    except (OSError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    if args.verify_sha256 is not None:
        expected = args.verify_sha256.strip().lower()
        actual = info["text_sha256"].lower()
        if actual != expected:
            print(
                f"error: text_sha256 mismatch: expected {expected}, got {actual}",
                file=sys.stderr,
            )
            return 1

    if args.symbol is not None:
        try:
            sym_info = extract_symbol_words(data, args.symbol)
        except ValueError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1
        if args.emit_sexp is not None:
            with open(args.emit_sexp, "w", encoding="utf-8") as out:
                out.write(format_arm64_sexp(sym_info))
        info["symbol"] = sym_info

    print(json.dumps(info, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
