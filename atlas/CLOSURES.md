# Higher-order row certificates

[rows.tsv](results/rows.tsv) maps each distinct generated definition to a HOL4 theorem. The index is zero-based in the corresponding KLambda file. The TSV is a navigation aid. Replaying the proof scripts produces the theorems.

| Theorem scope | Rows | Guarantee |
| --- | ---: | --- |
| normal | 4,919 | Same completed observations from a common initial world. Depths may differ. |
| callback | 126 | Same completed observations with the loaded-callback and equal-event premises in ready_sound. |
| heap | 11 | Same status, including exact handle or timeout, and related final heaps at every common depth from related worlds. |

This covers the generator, five F2 compilers, 21 Raft members and four higher-order residuals. The three out/member copies are checked byte for byte against fast. The old proof/split artifact is a negative test. It duplicates a closed lambda and must fail. The two mark rows in proof/shared call the same certified factory. The inventory rejects missing and surplus entries.

## What HOL4 checks

[ClosureRows](hol/ClosureRowsScript.sml) makes the symbolic derivation itself the relation between heap entries. Its only external table contains named dispatches. Every table assertion must have a structural proof. The lambda and thunk rules recurse on the bodies in the environments filtered by actual free-variable use. They check that both allocations are closed or both captured. A unary body gets a fresh universally quantified value, which can itself be a procedure or contain procedures. Invoke checks its operator expression and argument spine. It imposes no finite list of possible targets. Guarded induction discharges recursive dispatch and re-entry via the related heaps.

[IdentityRows](hol/IdentityRowsScript.sml) proves an exact characterization of handle equality. Closed allocations agree exactly at equal sites. Captured allocations agree exactly at equal supplies. Cross-class equality is impossible by parity. alias_preserved quantifies over every handle. adaptive_row covers every finite sequence of client choices based on earlier observations. This includes reuse of a previously returned handle.

[HigherKeys](hol/HigherKeysScript.sml) introduces symbolic fields, checks arities and connects them to key matching and pruning. higher_generated applies to every matching member of a table satisfying higher_table. higher_root uses the generator's root membership to eliminate the key premise. higher_clients carries this through adaptive re-entry. These are conditional theorems. A generated graph alone does not establish higher_table.

[HeapReplay](hol/HeapReplay.sml) constructs proofs from decoded expressions. [Schemas](hol/Schemas.sml) additionally proves a schema and its specialization theorem for every higher-order residual row. For example, inspect HigherReplay.factory_schema_2, factory_key_2, factory_row_2 and factory_clients. The source and destination byte checks are in factory_files. No list of lambda pairs is supplied by Python. The captured environments need not be identical. The current structural rules require matching site and argument identifiers, even for fresh allocations.

[Extra](hol/extra-run) replays all 650 extra compiler equations through the specialization and machine proofs. [NamedRows](hol/NamedRowsScript.sml) splits the resulting and original certified conjunctions into individually fetchable theorems. [The audit](hol/audit-named.sml) checks closed statements, tags, alpha-equivalence to the corresponding conjunct and actual destination index. [Inventory](hol/inventory.py) checks the source indices and joins these to the emitted names, keys and IR order.

## Limits

The replay proves the release, with the separate scopes above. There is no totality proof for certificate search on future generator outputs. The 11 concrete schemas and their coverage proofs are checked directly against decoded functions. A proof that arbitrary driver executions always produce higher_table remains open. The higher-order importer accepts literal and hole patterns, and the named-edge tactic handles same-arity dispatch and guarded removal of a fixed unary argument. It does not handle general mixed-arity pruning, arbitrary inlining or fuel changes across escaping closures. Failure stops the check. No rule substitutes an interpreter, source program or weaker certificate. Existing Raft callback rows still use ready_sound. Runtime representation and native execution remain separate obligations.

## Replay

Use HOL4 Trindemossen 2 and Shen/JIT 0.21. Set JIT_ROOT to the JIT checkout if needed. The archive excludes build caches and external tools.

- Run ./row-live to regenerate the generator, the Raft compiler, three closure compilers and their residuals, and all 21 voters in a temporary tree. It compares .cert, .ir, .kl and .shen. The shared-factory fixture has its own live check in ./universal-check.
- Run ./row-check for the full build including stage execution and productivity. It is expensive. With those prerequisites already built for the exact inputs, run ./hol/extra-run, ./hol/named-run, ./hol/higher-run, ./hol/higher-audit and python3 hol/inventory.py in order.
- Run ./heap-check for a standalone smaller replay of identity, closure, recursive and the two HOL counterexamples.
- [Replay summary](results/row-proof.log) and [live comparisons](results/row-live.log) record the checks on this release. This run reused the existing stage and productivity theories, reloaded the stage and clock audits and built the new proofs.
