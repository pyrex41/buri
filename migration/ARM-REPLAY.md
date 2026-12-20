# Historical ARM objects

These are inputs to G0 and G1. They do not establish any RV64 behavior.
The `arm-819.jsonl` lane records only compiled objects and glob references.
It has no assumption-query snapshots. Preserve the external dependencies
and decoder axiom disclosures in `scripts/check-arm.sh`.

On x86_64 Linux with Nix, Python 3 and the usual shell tools, run from the
repository root with enough RAM for the selected cap.

```sh
export ARM819_ENV="$(nix-build nix/arm/sail-model.nix -A env --no-out-link --arg modelLimitKiB 10485760)"
BURI_KEEP_ARM_BUILD=1 bash scripts/check-arm.sh
```

Use the printed ARM build directory as BUILD. After all Part B modules
compile, generate the observation file separately and review its diff.

```sh
python3 scripts/arm-index.py "$BUILD/b" > _build/arm-819.candidate
diff -u migration/arm-819.jsonl _build/arm-819.candidate
```

A second argument such as `Adds` or `Decode` selects a completed prefix
of the Part B module order. The extractor always includes the eight
instruction traces. It requires matching input files and nonempty objects.
Inspect compiler exit status separately. An observed object does not imply
that later audit, coqchk or mutation checks passed.

The default 7 GiB model build hit an allocation failure under emulation.
The 10 GiB retry produced the Islaris and Sail environment. The memory
parameter changes only the build limit. The original 7 GiB Nix derivation
is preserved. Historical object recovery used a disposable script copy
that retained the build directory in place of the cleanup trap.

## Part B observation

All eight instruction modules and ten BuriArm modules compiled with
Coq 8.19.0. There are 107 compiled proof declarations. The audit requests
cover a different set. They refer to 72 BuriArm declarations and the
imported SailArm.armv9.__DecodeA64 definition. The printed reports have
47 closed entries and 26 entries depending on all three of
ClassicalDedekindReals.sig_not_dec, ClassicalDedekindReals.sig_forall_dec
and FunctionalExtensionality.functional_extensionality_dep. The JSON
binds each report to the qualified name at its compiled reference span.
An absent request is unknown. Empty `queries` still denotes missing
general declaration-inspection transcripts. No coqchk or mutation verdict
is inferred from the compiler logs.
