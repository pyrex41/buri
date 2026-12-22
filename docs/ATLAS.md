# Generate a program from an executable specification

Atlas specializes a two-argument interpreter on a known program. The
generated program takes the remaining argument. For example, the
[expression interpreter](../atlas/examples/expression.atlas) knows how to
evaluate trees of additions and multiplications. Its static input is the
tree for `3*x + 2`. Atlas emits five KLambda functions and a loadable Shen
file. The smaller [affine example](../atlas/examples/affine.atlas) computes
the same expression from a pair of coefficients and emits one function.

## Run the workflow

Use Python 3.10+, Bash, coreutils, [Shen-JIT v0.21](HOL4-MIGRATION.md)
and HOL4 Kananaskis 14 for proofs. Set `JIT_ROOT` to the absolute directory
containing `build/shen-jit` and `HOL4_ROOT` to the one containing
`bin/Holmake` and `bin/hol`. Defaults are `_build/jit26-v021` and
`.tools/hol4-k14`. Run from the Búri root.

```sh
make atlas
make atlas-check
make atlas-test
make atlas-prove
```

The first command generates `_build/atlas/generated` or checks it if it
already exists. With default settings the last command generates its own fresh affine
example. With a custom ATLAS_SPEC or ATLAS_OUT, it verifies the selected
bundle in place. To generate a different program and run the trusted example:

```sh
make atlas ATLAS_SPEC=atlas/examples/expression.atlas ATLAS_OUT=_build/tree
"${JIT_ROOT:-_build/jit26-v021}/build/shen-jit" eval -l _build/tree/program.shen \
  -e '(output "RESULT ~A~%" (atlas.main 5))'
```

Expect `RESULT 17`. Loading generated Shen executes code. Only load output
from trusted specifications. Generation reads data and installs the
repository's Atlas tools, leaving emitted functions uninstalled.

To attempt a proof for a different input, start with a new pair of
coefficients. Use fresh paths for new artifacts.

```sh
mkdir -p _build
sed 's/(3 2)/(7 4)/' atlas/examples/affine.atlas >_build/seven.atlas
scripts/atlas generate _build/seven.atlas _build/seven
scripts/atlas check _build/seven.atlas _build/seven
timeout 1200 scripts/atlas-hol _build/seven.atlas _build/seven
```

## Input and outputs

[The Shen reader](../atlas/data.shen) accepts a single parenthesized
`(definitions static-data)` form up to 64 KiB. Each definition is
`(name (parameters...) body)`. Supply a binary `main`. Use proper lists,
lowercase identifiers, decimal integers of magnitude below one billion,
and the operators in [Atlas syntax](../atlas/base/syntax.shen). Use
`(q symbol)` for quoted data and `(call name ...)` for named calls.
The [Shen driver](../atlas/specialize.shen) checks binding and arity,
specializes with `nova.sc`, checks the entry and derivation with
`cc.verify`, and emits the program. The Python wrapper stages files,
runs the host and hashes artifacts.

| Bundle files | Purpose |
| --- | --- |
| input.atlas, program.core | Original bytes and allocation representation |
| program.ir, program.proof, program.tape | Residual rows, derivation and traversal history |
| program.cert | Emitter's row certificate |
| program.kl, program.shen | KLambda definitions and Shen loading forms |
| manifest.json | Host version, binary hash, source hashes, file hashes and evidence class |

Checking regenerates all listed files with the local toolchain and requires
byte equality. Changing the host binary requires a fresh bundle. The receipt
always reports HOL4 and native execution as unknown. A successful check
establishes reproducibility and the Shen row check only.

## What HOL4 establishes

Each proof run starts in a fresh `_build/atlas/replay.*` directory. Keep
`build.log`, `source-check.log`, `audit.log`, `negative.log`,
`source-mutations.log`, and `replay.sha256` with the exact inputs.
The command rebuilds the [checker source proof](../atlas/source32/README.md)
for ten fixed definitions, including their installation in Búri. It also
checks live stock, observed and installed checker outputs on Shen-JIT.
Two K14 tactic adjustments are applied to staged copies only.

[The program proof](../atlas/integration/AtlasAffineScript.sml) separately
reads the literal specification and emitted KLambda bytes into HOL4.
It interprets one source definition as a KLambda defun, passes a static
pair of nonnegative decimal integers and a dynamic integer to main, and
runs the single emitted defun on the same dynamic integer. Use spaces
and newlines. This adapter supports the common KLambda syntax of the
affine example. It does not implement Atlas sugar, general quotation or
multi-definition programs. The expression example has execution tests only.

For every mathematical integer input, the source must return a normal
integer with an empty trace and the target must return exactly that result.
The model uses Búri's P0, s0 and w0 with 100 source and 60 target steps,
exact integers and no heap or stack limits. The default demonstration
also proves the explicit result `3*x + 2`. A fresh HOL process checks the
general equality theorem against both files and rejects a changed target.
An unsupported program, exhausted budget or failed proof has no such guarantee.

## Import and remaining work

See the [proof package plan](ATLAS-PLAN.md) for dependencies, review criteria
and the next recursive example.

The imported archive had SHA-256
`ea7e78eab1d87fa9366422c6f16d31e2425b17959748948a8f8866e54e17c147`.
The original [checksums](../atlas/SHA256SUMS) include 37 prebuilt native
and BEAM files [intentionally omitted](../atlas/integration/omitted).
Seven pinned Búri inputs link directly to this repository's HOL4 sources.
CI checks the retained files and v18 statement pins with
`python3 -B tests/atlas.py --archive-only`. The local `make atlas-test`
also runs the executable regressions.
Archived logs describe earlier runs. Original scripts can write into the
archive tree, so use a disposable checkout for historical reconstruction.

1. Replay the full [v18 projection hierarchy](../atlas/finish31/README.md)
   and the links from the installed checker to its execution contract.
   Preserve the corrected obligations 31 and 32 and their original counterexamples.
2. Prove the data reader, allocation and emission correspondence for the
   supported Atlas language, including recursive multi-function output.
   Connect each serialized certificate to the exact generated definitions.
3. Compose with [production Shen-JIT verification](SHEN-MACHINE-CODE.md)
   for loading, runtime services, native code, bootstrap and resources.
   The current model result alone gives no machine-code guarantee.
