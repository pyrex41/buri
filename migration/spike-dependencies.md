# Recovering the LinuxProcessSemantics spike dependency

This note records how to reproduce the old RV64 process-model spikes. It is
dependency evidence only. It does not promote any spike to a current theorem
or make the Rocq model part of the HOL4 acceptance kernel.

## What the spike imports

The files under `spikes/jit-in-model/coq`, `spikes/gc-rate/coq` and related
spikes import these Rocq libraries:

```text
LinuxProcessSemantics.LinuxProcessSem
LinuxProcessSemantics.Riscv
LinuxProcessSemantics.Common
LinuxProcessSemantics.EquivalenceDefinition
LinuxProcessSemantics.Examples.*
```

`LinuxProcessSemantics.LinuxProcessSem` supplies the process state, memory
images, stack layout, filesystem, monad and run relation. `Riscv` supplies the
RV64GC decoder and instruction semantics. `Common` supplies simulation and
execution proof combinators. `EquivalenceDefinition` supplies the top-level
binary equivalence statements. The example namespace supplies generated code,
memory images and worked proofs.

## The actual repository and pins

The repository is
<https://github.com/theorem-labs/rocq-linux-process-semantics>.

The spike result files record this exact model commit:

```text
5e13f6b0f82936aa5d006438e07e265c5d9fcfc4
```

It is recoverable from the public repository. It is a historical revision,
dated 2026-11-03. The current repository head observed during this recovery is
`2233c9ca021f4f003dec956e068dfa9e9d8afd8a`, dated 2026-12-15. Do not use
current `main` to replay a historical result without recording the resulting
source and theorem changes. The public `v0.0.1` tag points to
`eef1659f0b30e39dd5ef93d651e30e510383bce8`, which is also different from the
spike model.

The old spike model describes RV64GC and the supported Linux version
6.18.46, kernel commit
`1f99e9ab748fc5c32120de9c4eca31abfe54a4d5`. Its README states that the model
is incomplete and has explicit `unmodeled` outcomes. It also states that the
model's Linux process start differs from QEMU user-mode startup. A QEMU run is
therefore not automatically a run covered by the process theorem.

## What the old setup actually does

`spikes/jit-in-model/setup.sh` is not a complete reproduction recipe. It
expects an unrecorded checkout at `/lps/src`, copies it to `/work`, creates an
opam switch named `lps` on OCaml 5.2.1, installs the latest packages satisfying
open lower bounds, and builds selected theories. There is no Dockerfile, image
digest, model URL, model commit or opam lockfile in that setup script.

The relevant declared requirements are:

```text
opam switch: OCaml 5.2.1
dune >= 3.23
rocq-core >= 9.2
rocq-stdlib
rocq-stdpp >= 1.13.0
rocq-stdpp-bitvector
coq-flocq >= 4.2
rocq-read-file
gcc-riscv64-linux-gnu
binutils-riscv64-linux-gnu
qemu-user
```

The old results say the successful environment used Rocq 9.3.0 and OCaml
5.2.1. This is an observation from the result artifact, not a reproducible
pin for all transitive packages.

## Recovery procedure

Run this on a Linux build host with opam and the listed cross tools, or in a
new image whose digest is recorded in the ledger:

```sh
git clone https://github.com/theorem-labs/rocq-linux-process-semantics.git lps
git -C lps fetch origin 5e13f6b0f82936aa5d006438e07e265c5d9fcfc4
git -C lps checkout --detach 5e13f6b0f82936aa5d006438e07e265c5d9fcfc4
cd lps
opam switch create lps 5.2.1
eval "$(opam env --switch=lps --set-switch)"
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install -y 'dune>=3.23' 'rocq-core>=9.2' rocq-stdlib \
  'rocq-stdpp>=1.13.0' rocq-stdpp-bitvector 'coq-flocq>=4.2' rocq-read-file
opam install --deps-only .
dune build theories/Riscv theories/LinuxProcessSem \
  theories/EquivalenceDefinition -j5
dune build theories/Common -j5
```

Then create the historical example directory and copy the three checked-in
spike definitions plus the generated memory images. `spikes/jit-in-model/build.sh`
generates `SourceMemImage.v` and `TargetMemImage.v`, but it does not create the
required dune stanza. The historical results explicitly say that the stanza
was added by hand. That missing step is the immediate reason the spike cannot
be replayed from the repository alone.

The build flags in `spikes/jit-in-model/build.sh` are:

```text
-static -nostdlib -nostartfiles -no-pie
-march=rv64g_zifencei -mabi=lp64d
-Wl,--build-id=none -s
```

The result checker invokes `dune build theories/Examples/jit_write_run_ns`
and `rocqchk` on the generated checker. It also runs both ELF files under
`qemu-riscv64`. Those QEMU runs are smoke evidence only.

## Why compilation is currently blocked here

This checkout has no `opam`, `rocq`, `coqc` or `dune` executable and no
recorded `buri-lps` container or image digest. The spike setup assumes a
private pre-existing `/lps/src` mount. The source can be recovered from the
public commit above, but the environment cannot currently be claimed
reproducible. Running a newer model head would also invalidate the historical
result.

The old result has enough information to reconstruct the source dependency,
but not enough to reconstruct the original image byte-for-byte. To close this
blocker, capture and commit a Linux image digest or a Nix/OCI build recipe,
lock the opam package archive and compiler versions, add the missing example
dune stanza to a generated replay script, and record hashes for the checked
model source and all generated ELF and `.vo` artifacts.

## Scope limits relevant to Búri

The spike proves one fixed self-modifying example in the historical process
model. It does not prove Shen-JIT, its emitter, the garbage collector, dynamic
code lifetime, cache coherence, executable `mmap`, reused arena memory or the
full Shen runtime. The model's documented QEMU startup difference also means
that the current Shen-JIT QEMU qualification cannot be substituted for a Linux
process-model proof.

Keep these records as a separate Rocq evidence lane while the HOL4 migration
and future RV64 machine model are developed.
