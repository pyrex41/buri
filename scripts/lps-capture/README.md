# LPS G0 capture replay

This lane records 41 observed Rocq objects. It makes no proof-validity decision. It excludes 31 spike files requiring unavailable binaries for gc_rate_code, emitter_code or s9bin_code.

Use Linux with Bash, GNU tar, coreutils, Python 3 and the active Rocq 9.3.0 switch described in versions.txt. Supply the Búri root and a prepared theorem-labs/rocq-linux-process-semantics checkout at 5e13f6b0f82936aa5d006438e07e265c5d9fcfc4. No existing build cache is used. A new output directory is required.

To prepare a clean LPS checkout, run Búri's spikes/jit-in-model/prepare-example on it. Generate the two historical ELF files with the pinned cross-toolchain and exact linker flags in spikes/jit-in-model/build.sh. Check their SHA-256 against spikes/jit-in-model/check-snapshots. From the prepared checkout run the following with SOURCE_ELF and TARGET_ELF set to those paths.

    ex=theories/Examples/jit_write_run_ns
    ns=LinuxProcessSemantics.Examples.jit_write_run_ns
    python3 tools/elf_snapshot.py "$SOURCE_ELF" "$ex/SourceMemImage.v" --prefix SourceMemImage --module-name Source --namespace "$ns"
    python3 tools/elf_snapshot.py "$TARGET_ELF" "$ex/TargetMemImage.v" --prefix TargetMemImage --module-name Target --namespace "$ns"

Run these commands from this script directory with BURI, LPS and OUTPUT set. The second command also works offline on the exported evidence directory.

    bash replay.sh "$BURI" "$LPS" "$OUTPUT"
    python3 index.py "$OUTPUT" >checked.jsonl
    cmp checked.jsonl "$OUTPUT/lps-930.jsonl"

inputs.sha256 binds the prepared Dune configuration, tools, LPS sources and generated snapshot sources and segment files. targets.tsv columns are source path, relative path under theories/Examples, then SHA-256 of source, glob, object, query request and raw output. recheck.txt records byte comparisons for the separate clean build against the first capture. All 41 object and 41 glob files matched. The original capture ran Check and Print Assumptions on 879 named declarations and Print All Dependencies on proof records. Query text is evidence only. If a digest differs, retain the logs for investigation.

The build runs two jobs with a 690-second timeout. Each query has a 45-second timeout and a 32 MiB output cap. Replaying with different toolchain paths or versions can affect fingerprints.

## Missing historical inputs

Run `python3 scripts/lps-capture/archive.py ARCHIVE_ROOT` against a mirror
of the original absolute paths. The three byte hashes in `archive.json`
come from the historical generators and emitter build pin. The manifest
lists all 31 waiting sources. A matching binary permits regeneration and
replay of those inputs only. It grants no proof credit. The reconstructed
GC binary differed from its pin and was excluded.

A second clean portable build of the 41 available sources reproduced
the complete JSONL inventory including query requests and raw outputs.
