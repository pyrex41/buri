# Package F12 · From lexical scope to allocation

All 32 target records match v11 exactly. The audit still reports 26 proved and six open. The [manifest](manifest/v12/targets.json) lists 56 supporting theorems under support_27. It pins the SHA-256 digests of ContextualKScript.sml (including certBound), base/syntax.shen and v4/ir.shen. No optimizer or checker changes and no fallback.

## What HOL4 proves

* **NamesM** relates the free-variable scan on normalized S-expressions to Machine.used. For any environment, including duplicate names, capture is nonempty exactly when the scan finds an enclosing binder. A parameter shadows a homonymous outer binder. Lookup of a captured name returns its nearest binding. The theorem sourceAllocationM equates closeK with the corresponding Fresh or Shared allocation. The first-free suffix search terminates for injective name families and skips collisions.
* **ValidM, WalkM and AccumM** model the successful branch of alloc.source after map n.def. The model uses numeric symbol IDs and requires a two-argument main, distinct definitions and parameters, valid calls and scoped syntax. validScopeM derives scope. classifyM preserves the free-name set, checks each allocation tag against the transformed body and proves all lifted helpers closed with no parameters. emittedAllocationM proves correct tags and distinct emitted function names. sourceCorrespondenceM proves exact output equality between Shen's reverse-accumulator algorithm and the forward model, including the order of nested helpers and the 16 padding expressions.
* **SlotsM** proves lexical hygiene through nested marker insertion. A marker avoids the enclosing scope and parameter. Scope ensures that the marker cannot capture a free use. Lowering preserves the exact used-name list. slotLookupM preserves visible lookups after entry. The two alignment lemmas still require body alignment and consistent allocation choices. Shared residual lambdas must be closed.
* **WireM and DecodeM** prove that raw alloc.lower on well-annotated expressions decodes to the typed lowering. The induction handles quotes, primitive argument lists, conditionals, sequencing, indirect calls, views and edges. The input relation supplies a consistent path-to-site mapping and policy, with separate shared and fresh tokens. The output relation restores erased site annotations existentially. It does not prove that a particular linker chooses these sites. The equations outside the accepted syntax carry no error-handling claim.

## Where the implementation enters the evidence

Run `JIT_ROOT=/path/to/shen-jit ./frontend-live`. The test loads the production Shen definitions and compares both sides of five source transformations and four residual lowerings with the archived transcripts. The examples include repeated binders, names in call and quote positions, nested lambdas, occupied helper suffixes 0 and 2, and occupied marker suffixes 0 through 2. The marker must be nova.slot3.

`python3 hol/frontend-m.py --check` checks that the transcripts produce the archived closed HOL equations. The encoder only encodes data. LiveM uses kernel evaluation to check the outputs. The first inputs are normalized by Shen, including one let expansion. This finite comparison does not verify parsing, n.expand, interning, integer limits, or the Shen interpreter. The recursive HOL definitions are handwritten models of the pinned algorithms.

## What remains for #27

The raw specWF domain still admits the [F11 counterexample](PACKAGE-F11.md). A universal claim about that domain cannot silently assume correct annotations. Establish execution correspondence for the public frontend and fix the interpretation of the manifest placeholders. Prove semantic preservation of helper lifting, then show that driving preserves the origin and policy of every closure, keeps shared bodies closed, and produces aligned bodies. Discharge those premises for every generated row before applying graph closure. The three projection tests are executable evidence. The universal projection theorems remain open.

## Reproduction

Run `./verify-f12` for archived checks. With the HOL4 toolchain and prior theories built, run `./hol/package-f12-run` and `./hol/package-f12-audit`. The full chain starts at `./package-f12-check`. Run `./contracts-live` for the projections and `./contracts-proofs` for the Shen and ANVIL checks. See results/m for the incremental build, audit and live logs.
