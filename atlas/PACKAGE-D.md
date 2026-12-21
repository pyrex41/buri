# Escaping closures and source origins

This page records the version 3 milestone. [Execution inversion](INVERSION.md) closes the remaining target in version 4.

[Manifest v3](manifest/v3/targets.json) preserves all 32 statements and dependency edges. The [audit](results/d/audit.log) matches 17 actual HOL conclusions by alpha equivalence. [Status](results/d/status.json) distinguishes partial target 16 from the 14 still open. A proved implication can be used before we know how to establish its hypotheses for every compiler output. This matters for 17 and 18.

| ID | HOL result | Exact scope |
|---|---|---|
| 14 | CaptureD.capture_environment_related | The same lexical free-variable filter on environments with matching binder names and related values preserves the relation. This covers shadowed variables, thunks and closure-valued captures. visibleD also relates first-match lookup. |
| 15 | AllocateD.allocation_world_extension | Both actual AllocationIR.allocate calls extend a structural world with related handles and slots. The two bodies may differ. Proving semantic extension additionally requires admissiblePair for those bodies. |
| 16 | Partial | For any graph, emitted_originD resolves live paths and key_identityD proves shared handles equal exactly when their paths agree across keys. General correspondence to the original lexical occurrences is still open. |
| 17 | InvokeD.closure_alias_preservation | For any two pairs of procedures related in one semantic world, physical reference equality agrees both ways, even with different address spaces. |
| 18 | InvokeD.indirect_application_sound | For every positive observation depth, applying two related procedures to related arguments in evalK gives related computations one depth lower. This includes the fault on passing an argument to a thunk. |

## What the worlds guarantee

Structural worlds record two programs, heaps, site maps and a partial bijection. Related heaps have related events, globals and visible slots. Shared addresses are twice the index of an origin. Fresh addresses use an odd counter that advances on allocation. The registry uses the first occurrence of a path. RegistryD extends the finite lookup with an injection above the registry size for the total-function interface. Every live lookup is proved in range. No execution takes an alternate compilation path.

The semantic world additionally used for application is WorldLogic.kr. Its step index counts future observations. Its computation relation matches every non-timeout evaluation in each direction at a possibly different clock, preserving faults, results, events and related worlds. semantic_extension requires a proof of the new bodies under future worlds. Structural slot compatibility alone cannot imply that two different programs return equivalent results.

EscapesD.capture_and_apply discharges that obligation for a fresh closure returning a captured value, including another closure. ClientsD.reindexedD uses reversed registries and proves related application of a shared identity function at addresses 0 and 2. ClientsD.client_replayD separately provides arbitrary argument data and finite subsequent client replays for closed Package B graphs using the same addresses. The general renamed-world rule in 18 is unary.

## The remaining proof for 16

A registry can faithfully intern a fabricated path. That is why 16 stays unbound. SourceD computes lexical paths from classified code. OriginD ignores literal payloads, view patterns and edge keys. quoted_dataD exhibits a false positive of the older conservative registry scan. The linker is unchanged.

DriveD.route_originD proves source membership by mutual induction over expression and argument-list decisions. It covers constant replacement, closure headers, chosen and retained branches, calls, operators, and retaining or deleting an argument while advancing the original position. These rules concern provenance only. They confer no permission to discard effects. DriveD.routed_onlineD lifts the result through the embedded worklist given local rows, a frontier bound and routing derivations. OriginD.graph_pathsD proves exact ordered origins for actual onlineV3 execution on the wfS grammar of literals, events, nested closures and restricted calls. chain_onlineD covers unbounded packet captures.

The missing bridge is inversion of successful onlineV3 runs for arbitrary well-formed programs. Derive the route for each selected body starting at its actual function name, show that worklist collection and finish preserve those source associations, and compose with registry uniqueness. Since 16 already assumes a run, this can proceed by induction on a successful execution without proving productivity first. No successful certificate check may be added to the frozen premise.

## Reproduce

Use the prerequisites in [PACKAGES-AC.md](PACKAGES-AC.md). Run from the project root.

- ./verify-d runs archived checks including the manifest and independent source comparison.
- ./contracts-proofs runs the Shen, ANVIL and THORN checks. ./contracts-live regenerates F3, F2 and F1 and compares output bytes.
- ./package-d-check rebuilds the historical chain and Package D. With the previous HOL dependencies built, run ./hol/package-d-run then ./hol/package-d-audit and ./hol/package-d-mutation. The recorded run rebuilt the ten D theories using cached prerequisites.
- hol/origin_data.py checks all 9,667 equations in 51 artifacts against classified source and ordered proof headers. The 203 rows with allocations contain 247 fresh and four shared occurrences. It removes quoted payloads, view patterns and edge keys before deduplicating to 22 live skeletons. WitnessD checks nonempty live paths and source membership by kernel computation on all 22. The file parser, mapping to skeletons, binder and policy comparison and artifact counts remain external. The [negative tests](results/d/mutation.log) alter the lexical root and the reindexed address independently.

The proof extends the allocation-aware core. General compiler issuance, Shen runtime correspondence and native execution are separate obligations.
