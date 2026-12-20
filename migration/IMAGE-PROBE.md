# Historical image measurements and decoder probe

The two observation files bind four exact source files to their compiled
objects, glob references and inspection transcripts. The measurements and
probe do not supply a new proof. In particular, an aborted lemma is absent
from the compiled library even when its start appears in a glob.

## Rebind retained evidence

From the repository root, set WORK to the retained staging area and DEPS
to the retained Coq 8.18 Buri object directory corresponding to
`migration/jit-818.jsonl`. The commands write to stdout and use a transient
subdirectory of WORK to regenerate and compare the image input.

```sh
python3 -B scripts/spike-observations.py image "$WORK" --deps "$DEPS" > _build/image-818.candidate
python3 -B scripts/spike-observations.py probe "$WORK" > _build/probe-819.candidate
```

Each query directory holds Inspect.v, raw.log and SHA256SUMS. The two
image module aliases named B are included in the module prints. Individual
checks and assumption requests cover 30 definitions across ImgRun, ImgSum
and ImgMut. There is one definition in the probe. No coqchk result is
inferred. These are object observations with empty proof coverage.

## Image input and compiler

The named Shen/JIT v0.6 build is documented in docs/SHEN-JIT.md and
docs/SHEN-JIT-IMAGE.md. Source commit
`934cfa56a5723165c63bf679f15d2d5214955a5d` used the repository RV64
arena patch, Zig 0.13.0 and the exact build directory /lps/p6/sj.
The local rebuild used an existing macOS bootstrap and kernel for Stage 0,
verified the generated files against generated.sha256, and used the Linux
arm64 RV64 cross build and QEMU for the runtime and image. The following
SHA-256 digests match the historical pins.

| Input | SHA-256 |
| --- | --- |
| RV64 ELF including image | e0acd5132a9d876e7618bf1f400706abd82330d18458d209ee064d81d3c10c8d |
| Runtime | 13afde42c3f42de360c3aa7a8ad62ddafed5f281457fd8a34dbd994b3a3f71c4 |
| Image | fd8485a556e7461352dc61860253c4013073c7adb0004b4e3cefc52c3f0bc18f |
| Stage 0 forms and SBC manifest | ec9b387204471bfce36162019601b89493eb29abc4e42e8b8424d0ab903ab736 |

Set ROOT to the repository root. WORK holds the ELF at output/shen-jit and
the generated Stage 0 inputs in src/build/stage0. Preserve the relative
arguments below because the reader records them in a source comment.

```sh
cd "$WORK"
mkdir -p image
cp "$ROOT"/spikes/image-decode/Img*.v image/
python3 -B "$ROOT/spikes/image-decode/image_to_rocq.py" output/shen-jit src/build/stage0 image/ImgData.v
cd image
for name in ImgData ImgRun ImgSum ImgMut; do
  "$ROOT/scripts/rocq" coqc -time -Q "$DEPS" Buri -Q . Buri "$name.v" > "$name.log" 2>&1 || exit 1
done
```

Coq 8.18.0 accepts the original imports unchanged. The historical 9.3
measurement script rewrites Coq to Stdlib and was therefore bypassed.
The observed total was Some (955, 0). The writer baseline had 27 matches
and both mutations had 26 matches and one "differ print". ImgSum.v line 20
resolves sealed_by_file to JitImage.JitImage.sealed_by_file. Its s_sealed
print is a function and gives no concrete sealing tally.

## Decoder probe

The retained probe directory contains the original BuriDecodeProbe.v.
Use the Coq 8.19.0 SailArm and SailStdpp environment from ARM-REPLAY.md,
with the same Part B load paths and the probe directory mapped to BuriArm.
The source comment describes a historical 8.18 setup. The recovered object
used 8.19. The glob records a proof start for chez_0014_decodes_to_adds,
but the source ends in Abort. Print Module shows only chez_word_0014 and
Fail Check confirms the lemma is absent. The object inventory excludes
the aborted proof start and retains the original glob hash.
