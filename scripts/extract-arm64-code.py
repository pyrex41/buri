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

    print(json.dumps(info, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
