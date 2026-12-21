# Universal observational preservation

The active manifest is manifest/v16/targets.json. Only #29 changes its proposition. It uses the exact allocationWF precondition of #28. The kernel also proves the negation of v15 #29, since its issuance conjunct is impossible on raw specWF. This refutes unconditional issuance on that domain without claiming a behavioral counterexample. Every publicO success satisfies allocationWF. No static or dynamic data premise was added.

## What is observed

The previously open specRun interface uses the calling conventions in the manifest. Two arguments select the source reader and entry 2. One selects the residual reader and the dispatch label of the last record. Other arities are outside the theorem. The visit induction proves that this record names the initial key. Running the residual needs only the residual and the dynamic datum. The entry_execution theorem connects each run to the same link used by the checker.

The previously open specObsEq interface compares two kinds of observations.

* Existing replay histories include ordered events and exact statuses, including faults and returned procedure identifiers. Each next request may depend on the entire history and reuse old closures, including aliases. Each invocation gets its own existential fuel bound.
* prefix29 records the completed history and an arbitrary finite prefix of the cumulative events during the next invocation, even if it never completes. This includes the initial invocation with an empty history. It distinguishes silent divergence from divergence after emitting an event. Equality for all finite prefixes also distinguishes infinite traces that differ at any finite position.

Elapsed time, internal fuel and private heap representations are outside the observation. Divergence is absence of completion at every clock. The explicit divergence_preserved theorem covers entry, and replay equality applies to every finite sequence of client requests.

## Proof structure

The prefix and rescue scripts prove that evaluation appends events and that sequential evaluation and exception handling preserve matching prefixes. traceF requires every sufficiently large clock on the other side to extend the events seen at a given clock. The two directions have independent thresholds. The delay script handles padding and changed costs. The rules, vectors and guard scripts adapt the existing retiming and argument proofs to this stronger conclusion by induction over the unchanged certBound rules. No certificate fields or new obligations for the generator are needed.

The observe script lifts the guarded result to adaptive clients. The client script composes entry_execution, check_implies_closedBound, clientsBound, bounded_prefix_clients and unconditional_certificate_issuance. The public theorem follows from public_allocationWF.

## Replay

From an extracted Atlas root with HOL4 on PATH run

```sh
sha256sum -c SHA256SUMS
./finish27/bootstrap
./finish29/run
```

With #28 already built, just run ./finish29/run. It builds Atlas29 and reloads it into a fresh HOL session, checks the exact #27–29 statements and the negated raw statement, and compares the regenerated ledger. This run used existing dependencies with ATLAS_HOL_BUILD=hol/dev. It did not rebuild the entire historical stack. Results for #1–26 are inherited.

For the independent Shen/JIT v0.21 checks, set JIT_ROOT to the directory containing build/shen-jit and run ./contracts-live and python3 audit27/live.py. Their logs are included. The regression runs do not discharge #30–32. Those require interpreter admissibility, representation, and exact artifact production. The HOL result covers the embedded driver and linked evalK semantics. Host execution correspondence and an executable decision procedure for specCheck remain separate.
