# Atlas v3 — closure identity and argument reconstruction

The online driver in `allocation/ir.shen` classifies a lambda on the lexical source before driving. Its abstraction rule emits a closure with a quoted policy and path, plus an origin node in a separate derivation. A path identifies an occurrence in the elaborated program, including its enclosing definition. It is stable across specialization keys for that program. An edit can change the path.

A shared occurrence is lifted into one nullary helper. The existing 16-step site wrapper keeps the helper above the inlining threshold. Two syntactically identical sites still get separate helpers. A fresh occurrence uses the runtime allocation supply on every evaluation. The KLambda backend binds and reads a private slot to keep the closure capturing even after all source captures disappear. The slot adds work. No speed claim is made. Invalid or absent headers and missing evidence are errors. There is no recovery by rerunning a less aggressive compiler.

## Reproduction

Use the HOL4 and Shen JIT 0.21 setup in WITNESS.md. From the Atlas root run any of the following.

- `./verify-allocation` uses Python alone to check archived equations, origin trees, classified inputs, IR, emitted KL and Shen wrappers. It also runs negative tests.
- `./allocation-live` bootstraps the online driver in a fresh directory, self-applies it, executes the generator and compiler, tests closure identity on Shen, compares the 21 deployment plans with the old profiles and compares the generated artifacts byte for byte. The fast profile lives in out.
- `./allocation-check` runs live generation and the prerequisite shield build followed by the new HOL theories and audit. With shield theories already built, run `./hol/allocation-run && ./hol/allocation-audit`.

## Evidence

The live run produced 3,240 generator equations, 3,525 system compiler equations and 929 equations for 21 members across five profiles. Including the five additional example compilers and their residuals, the independent validator checked 8,519 equations. The examples cover static and dead capture removal, one fresh site in two keys, one shared site in two keys and two identical but distinct closed sites. The validator rejected changes to policy, path, evidence and node kind. Logs and inputs are in results/allocation. Earlier drivers remain regression targets.

## HOL4 claims

- AllocationData imports the actual v3 online core through the existing shallow embedding. AllocationKeys reuses the search proof scripts against that definition. The theorem emit_origin evaluates abstraction for arbitrary policy, path, binder and child pair. It proves agreement of the two emitted headers. It does not establish that every incoming path was chosen correctly.
- AllocationReplay.online_every_key quantifies over all legal signature keys, including zero arity. It proves the v3 params and actuals helpers implement the same pruning operation. Only quotes disappear. A shaped pair consumes one entire argument. Reconstruct.restore_exact characterizes success in both directions, rejecting surplus, missing or shape-inconsistent arguments. key_environment restores the full ordered binding list. online_selected_rebuild handles nonempty histories under the ancestor and shape premises. blanks_rebuild covers all-dynamic signatures.
- WorldLogic.kr relates heaps at each finite observation depth. A partial bijection preserves equality including aliases inside pairs, globals and event lists. Each mapped closure at positive depth must support related arguments in every related future world at the previous depth. Both directions quantify over completed runs and allow different fuel. Results may be values or faults, and handles can escape. client_apply and client_force consume one observation level. hide_left and hide_right admit extra private heap entries.
- AllocationReplay.reconstruct_from_residual derives the full related argument vector from a matching source call, related keys and related pruned actuals. The destination vector is existentially produced. restored_alias gives equality reflection at all argument positions.
- AllocationIR separates even shared handles and odd fresh handles. allocate_related extends the relation given injective site maps, a reservation invariant and admissible saved bodies. identity_pair discharges the body premise for identity functions with arbitrary environments. closed_site, captured_site and fresh_lower connect allocation to Machine.closeK, including the private marker.

## Open obligations

The new results cover helper execution, reconstruction and allocation. They leave a semantic proof for every generated body open. In particular, proving the private slot preserves body behavior requires a scope and evaluation argument beyond the handle calculation. The whole frontend, site numbering, generated graph and backend still need to establish the premises together. The relation compares completed observations. It does not prove infinite trace equivalence. Historical whole-driver theorems apply to their original embeddings. The new projection runs are live tests with independent replay. The embedding, native runtime and Python validation are outside the HOL kernel.
