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
already exists. The proof command always rebuilds the affine and recursive examples.
It also checks a candidate bundle. The default candidate is the recursive
example. Supply ATLAS_SPEC and ATLAS_OUT together to select another. To generate a different program and run the trusted example:

```sh
make atlas ATLAS_SPEC=atlas/examples/expression.atlas ATLAS_OUT=_build/tree
"${JIT_ROOT:-_build/jit26-v021}/build/shen-jit" eval -l _build/tree/program.shen \
  -e '(output "RESULT ~A~%" (atlas.main 5))'
```

Expect `RESULT 17`. Loading generated Shen executes code. Only load output
from trusted specifications. Generation reads data and installs the
repository's Atlas tools, leaving emitted functions uninstalled.

To try a new static input, keep the interpreter and change the arithmetic
tree. This square example emits three functions. Use fresh paths for new
artifacts.

```sh
mkdir -p _build
sed 's/(add (mul (const 3) (arg)) (const 2))/(mul (arg) (arg))/' \
  atlas/examples/expression.atlas >_build/square.atlas
scripts/atlas generate _build/square.atlas _build/square
scripts/atlas check _build/square.atlas _build/square
timeout 1200 scripts/atlas-hol _build/square.atlas _build/square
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

Each replay starts in a fresh `_build/atlas/replay.*` directory.
The checker audit covers the fixed block of ten definitions in
[check.shen](../atlas/check32/check.shen). A separate live comparison runs
stock, observed and installed checkers on Shen-JIT. K14 needs two explicit
tactic adjustments in the staged execution proof.

The affine and [recursive expression proofs](../atlas/integration/AtlasTreeScript.sml)
read literal specification and KLambda bytes. The recursive source reader
distinguishes variables, quoted data and calls. The target reader parses
every definition in order. It checks the expected names and arities, installs
the five functions, then invokes atlas.main. Both examples return
`3*x + 2` with an empty trace for every mathematical integer x. A separate
mutation test checks reordering at input 5. Missing, duplicate and extra
definitions fail the inventory check.

### How to verify another bundle

1. [Shen](../atlas/integration/rows.shen) reads the input and artifacts as
   data, reconstructs the allocation program and checks the supplied proof
   and history tape with cc.verify. It also compares keys, ordered names,
   parameters and helper calls.
2. [AtlasRows](../atlas/integration/AtlasRowsScript.sml) reconstructs an
   ordered list of function definitions from the IR and certificate.
   Validation requires success and exact equality with the decoded KLambda
   definitions. The theorem validated_execution covers every entry,
   evaluator budget and model world for these installations.
3. [AtlasProgram](../atlas/integration/AtlasProgramScript.sml) proves a
   separate semantic obligation per candidate. Symbolic evaluation must
   establish for every x that the specification returns a normal integer
   with an empty trace and the reconstructed rows produce that same result.
   The specialization_sound theorem transfers this proof to the emitted
   KLambda. A new HOL process checks the instantiated conclusions against
   the artifact bytes and checks for open hypotheses and free variables.

The example evaluator uses P0, s0 and w0 with exact integers, no modeled
stack or heap limits and a fixed step budget. The original affine proof
uses 100 source and 60 target steps. The recursive and candidate proofs
use 600 steps per side. Candidate support is limited to a binary main,
user-defined helpers with declared arities and the first-order operations in treeRead and
rowExpr. Use spaces and newlines, nonnegative decimal literals of up to
nine digits and lowercase identifiers. Dynamic inputs may be negative.
Proof search may fail even for a valid program.

The reader collects declarations before checking calls, including forward
references. Try a three-argument helper with the following command.

```sh
make atlas-prove ATLAS_SPEC=atlas/examples/helpers.atlas ATLAS_OUT=_build/three
```

`AtlasFamily.affine_family` proves the result `a*x+b` for all mathematical
integers a, b and x whenever the decoded source and certified rows match
the templates and the output validates. The 3,2 bundle witnesses these
premises. An independent reload also checks that the same bundle fails
the 3,9 shape. The parser still limits which coefficients can be written.

Run `scripts/atlas-plan` with ANVIL at `../ANVIL/build/anvil` or set
`ANVIL` to the executable. THORN searches for the fixed and dynamic
argument structure. HOL4 replays the stored trace without ANVIL and
rejects swapped positions. Equivalence requires a separate proof.

HOL4 checks proof count, entry and tape key alignment. It also checks
each key against the declared function arity and the hole, quote and
shape patterns. [AtlasHistory](../atlas/integration/AtlasHistoryScript.sml)
proves that every checked record has a path to it from the root through
declared calls. Each caller record must carry the remaining history
suffix. The root has an empty history. A mutation with unchanged row keys
passes the older envelope check and fails the path check.

[AtlasBundle](../atlas/integration/AtlasBundleScript.sml) binds the seven
literal files in one conclusion. For each row, the parameter check
looks up the source function and removes precisely the quoted arguments
from its formal list. Holes and shape patterns retain their parameters
in source order. This checks the result of parameter selection. It does
not establish that the selector produced each supplied pattern. For first-order programs whose allocation
pass preserves decoded definitions, HOL4 checks `program.core` against the
input and proves that invoking that core on the fixed datum agrees with
the source and the generated program on every integer. If allocation
changes the definitions, this proof rule does not apply. A different
lowering needs its own correspondence proof.

K14 now reconstructs rows and proof nodes from the decoded core and
supplied tape. `AtlasDerivation.replayed_bundle` combines that check with
the seven candidate files. The selector handles first-order flat quote
and hole patterns. The replay checks branch decisions, dispatch argument
order and edge reasons. Four mutations pass the old envelope check and
fail reconstruction. Uniqueness holds for fixed decoded core and tape.
This does not establish equivalence to Shen's selector on arbitrary histories.

The archive replay uses the [wire decoder](../atlas/integration/wire-decode.sml)
and a fixed injective symbol table with unsigned decimal literals up to nine
digits. For both fixtures HOL4 parses the actual input, core, IR and proof,
proves allocationWF and evaluates the archived online driver to those rows
and proof nodes. `AtlasWire.verified_tree` and `verified_affine` derive
modeled checker acceptance and equal observations for every dynamic input
with no stack limit. The stronger `accepted_tree`
and `accepted_affine` theorems decode each actual program.tape, prove
sc_verify and show that the modeled source checker returns true with
empty output for every sufficiently large fuel budget under that stack
condition. This result applies to these two serialized inputs.

Both jobs check the [same ten file hashes](../migration/atlas-wire.sha256).
This ensures reproducible inputs. A proof relating the two decoders and
connecting the archived semantics to emitted KLambda is still required.
### Preservation from checker acceptance

[AtlasSound](../atlas/integration/sound.sml) proves `serialized_sound` and
`validated_observations` for arbitrary files in the archive decoder's
domain. No premise says the online driver generated the residual.
With unlimited stack, the validator requires all of the following.

- The input decodes to the supplied core and static argument. The IR
  and proof headers name that argument's root.
- The core satisfies `allocationWF`.
- The last residual row names the root. Reversing the recursive fixture
  preserves membership but changes the entry, as `reversed_tree_entry` shows.
- The modeled source checker returns true with the exact decoded tape.

Under these conditions the source and residual have equal Atlas observations
for every dynamic input. Both fixtures satisfy the validator. This is
a sufficient condition. It does not say the unguarded checker verifies entry
position or that the external Shen process implements this validator.

K14's `replay_validated_semantics` exposes the same row payload in IR and
reconstruction. Its emitted-program conclusion still assumes `specializes`,
which includes semantic equality. The open B3 step is to derive the target
semantics from the archive result and the emitted definitions.

The instance proof establishes equivalence directly. It gives no general
theorem that every cc.verify success is sound, no guarantee that every
specification specializes, and no guarantee for the Shen loader or native
execution.

Keep the candidate directory and replay.sha256 with build.log,
source-check.log, audit.log, tree-audit.log, rows-audit.log,
program-audit.log, bundle-audit.log, history-audit.log, family-audit.log, rows-shen.log, negative.log and source-mutations.log.
The generation receipt remains unchanged. The [CI workflow](../.github/workflows/atlas.yml)
builds the locked host, runs regressions and publishes separate replay logs.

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
### Rebuild the imported proofs

With GNU sed, Poly/ML 5.9.2 and the locked v0.21 host available, run
`scripts/atlas-archive v18`. This builds the HOL4 revision pinned by Atlas
and stages the archive under `_build/atlas-archive`. Keep `atlas/hol/build`
absent in the source tree. Set `JIT_ROOT` to the host checkout and optionally
`ATLAS_HOLDIR` to a clean checkout of the recorded HOL4 revision.
The default builds HOL4 from scratch. An explicit checkout may reuse binaries.
The driver records tool hashes and checks tracked source revisions. This
does not establish binary provenance for a supplied host or toolchain.
The archive uses a different HOL4 release from the K14 candidate replay.

A fresh [v18 audit](../migration/atlas-v18.audit) matched all 32 conclusions.
The [projection hierarchy](../atlas/finish31/README.md) includes corrected
claims 31 and 32 and proofs refuting their v17 predecessors. The audit file
records the observed names. HOL4 checks the actual propositions in a new
process before the driver compares that list. Preserve the generated
`atlas/hol/build/atlas31-check.log`, `bootstrap.log` and `v18.log`.

Run `scripts/atlas-archive links` to rebuild through the five source links
and [AtlasChecked](../atlas/integration/checked-specialization.sml). Retain
`links.log`, `atlas/hol/build/source-link-check.log`, `checked.log` and
`link-audit.log`. All five links and both new theorems passed fresh reload.

- `source_execution` requires `specWF` and no stack limit. It distinguishes
  exhaustion below the fuel threshold from a Boolean result above it.
- `source_acceptance` uses the stronger `allocationWF` premise and no stack
  limit. It equates `specCheck` with existence of a store installed from
  the fixed checker source, witness and fuel yielding true in Búri's model.
- `checked_specialization` derives existence and uniqueness of the formal
  online output pair, modeled acceptance and observational equality for
  every dynamic input. The audit instantiates this with a binary interpreter
  returning its second argument and arbitrary static data.
- `online_correct` applies to any supplied pair satisfying `specOnline`.
  Acceptance alone does not establish this premise. The result concerns
  [Atlas observations](../atlas/finish29/README.md) at the datum boundary.

### Remaining connections

1. Prove the data reader, allocation and emission correspondence for the
   supported Atlas language, beyond the directly checked recursive instance.
   Connect each serialized certificate to the exact generated definitions.
2. Compose with [production Shen-JIT verification](SHEN-MACHINE-CODE.md)
   for loading, runtime services, native code, bootstrap and resources.
   The current model result alone gives no machine-code guarantee.

### Continuous replay

The archive job runs `scripts/atlas-archive-ci` on Linux. It builds the
locked Shen host, provisions Poly/ML from flake.lock and starts a clean
HOL4 build. The archive and K14 jobs publish separate artifacts. A passing
job qualifies its own commit and proof scope. The v18 audit list alone
cannot replace kernel replay.
