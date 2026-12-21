# Execution inversion closes Package D

[Manifest v4](manifest/v4/targets.json) binds target 16 to SiteI.site_mapping_complete. The [audit](results/inversion/audit.log) compares 18 HOL conclusions to their frozen statements. The 32 names, statements and dependency lists are unchanged. [Package D](PACKAGE-D.md) describes targets 14, 15, 17 and 18 and records the earlier partial result.

```sml
∀p s r d. specWF p ∧ specOnline p s r d ⇒
  specTotalOrigins p r d ∧ specInjectiveAcrossKeys p r d
```

The input is a classified, allocation-aware program. specOnline means that the embedded onlineV3 entry point on p and s yields the encoded root key, residual rows r and evidence d. It uses the existing acalls semantics. There is no supplied trace, successful checker premise, productive worklist premise or alternative execution path.

For every live closure path under any emitted key, the theorem supplies a source function selected by first-match lookup, lexical path membership in that function, and an in-range first index in the flattened site registry. Across arbitrary keys and heaps, allocating shared handles yields equal results exactly when their paths coincide. Lexical paths include the function name. The same path may occur in several rows. Fresh allocations continue to use the counter in AllocationIR.

## Proof structure

1. [Invert](hol/InvertScript.sml) unfolds the actual fork selected by each function address. A successful bind splits into two successful computations at the same caller clock. The proof follows projection, unary and binary folding, materialization, argument deletion, widening and dispatch. headerI identifies the exact residual closure header and its accompanying proof node, including the path, policy, binder and child.
2. [Lexical](hol/LexicalScript.sml) proves drivingI by simultaneous induction on raw expressions and argument lists. It permits arbitrary environments, specialization patterns, histories, paths and execution clocks. Chosen branches retain the original 1 or 2 prefix. Deleting an argument leaves the positions of the remaining arguments unchanged. Quoted data and abstract view patterns are opaque.
3. [GatherI](hol/GatherIScript.sml) inverts select against the original definitions, including first-match lookup. Mutual induction on execution fuel for work and push preserves the invariant on accumulated rows. splitI recovers one row sequence whose projections are precisely the emitted bodies and proofs. No history bound is needed to invert an existing run.
4. [SiteI](hol/SiteIScript.sml) instantiates registry lookup and cross-key allocation theorems on that sequence. general_sitesI proves the result for every table of structurally legal expressions, even without the additional entry, scope and arity checks in specWF. The proof works on the actual embedded program and does not assume DriveD.routeD.
5. [ExampleI](hol/ExampleIScript.sml) proves packet_wfI and packet_onlineI for the two-row packet program with arbitrary static data and any finite nesting of captures whose binders avoid shadowing the packet parameter.

## Limits and next step

Target 16 assumes the driver returned. Target 24 must prove that a result exists. Path membership does not by itself establish the semantics of the body at that path. The general semantic extension from Package D still requires related closure bodies. Target 18 applies a related pair of procedures to related unary arguments. It does not construct that relation for arbitrary optimized code.

Package E can reuse the successful primitive and branch case splits. It must strengthen their conclusions with evaluation and effect preservation, prove the inline and fold rules, and derive evidence for every row. The importer, Shen runtime and native backends remain outside this core theorem.

## Reproduction

Use the toolchain described in PACKAGES-AC.md. The recorded build recompiles Invert, Lexical, GatherI, SiteI and ExampleI on the previous HOL prerequisites. The audit also loads the earlier Package D theories.

- ./verify-inversion checks the archived regressions, source equality between the imported and live-suite drivers, and manifest integrity.
- ./contracts-live regenerates all three projections and compares output bytes. ./contracts-proofs exercises Shen, THORN and ANVIL.
- ./inversion-check runs the complete historical chain and the new proofs. With the historical prerequisites already built, run ./hol/inversion-run, ./hol/inversion-audit and ./hol/inversion-mutation in sequence.
- The negative test builds a separate modified embedding in which the closure header contains Nil while the proof retains its original path. It requires failure specifically at abstractionI. The actual compiler remains unchanged.

See the [build](results/inversion/build.log), [status](results/inversion/status.json), [live comparisons](results/inversion/live.log) and [mutation result](results/inversion/mutation.log).
