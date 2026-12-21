# Handwritten cc.verify in Búri

From the Atlas root run `./native32/run` with the HOL4 and Shen JIT environment used for replay32. The full run checks the parent ledger and live projections before rebuilding AtlasNative. To compare another Búri checkout use `./replay32/compare /path/to/buri`.

## The execution theorem

The fixed store machineU contains the ten functions parsed from the captured checker.kl bytes, KLambda support functions, primitives and the compiled online driver. Its contents are independent of the inputs. The program calls cc.verify by name with five variables. The caller supplies the program, static input, residual, derivation and raw history witness in the input environment. No host validation, selector, collector, tape expansion, execution oracle or retry runs before the call.

The following results are printed verbatim in results/hol.txt.

* verify_threshold proves that for every specWF program, any static input, residual, certificate and raw tape, and a profile with no stack limit, a finite threshold exists. Below it Búri runs out of fuel. At and above it Búri terminates with the exact sc_verify Boolean and an empty trace.
* native_specCheck exposes Búri run and the literal cc.verify call. For allocationWF sources, specCheck holds exactly when some witness and machine fuel give true.
* native_closedBound derives the unchanged semantic graph condition from every accepting run.
* native_online supplies a walk witness for modeled online outputs. General graphs can include disconnected rows. The existential witness in native_specCheck is essential.

## Proof structure

The setup and prefix scripts assemble the HOL proof. The base and lower scripts reuse the earlier simulation proofs with a symbol representation that also matches the captured constants main, q, hole and shape. Other IDs use a disjoint encoding. The symbol injection and structural equality proofs cover arbitrary IDs. The driver table uses packed arguments. The two fn bindings produce partial applications and the adapters pack the three curried arguments and call driver entries 22 and 28.

The proof procedure in engine.sml derives expression evaluation theorems from the parsed bodies. Short-circuit operators retain conditional premises for the branches they execute. The induction over cc.rows discharges them using the key and history checks, driver productivity and uniqueness. The choice terms in choices.sml are mathematical witnesses in these proofs. They never appear in the runtime store or entry program.

The support library in lib.sml implements the operations used here. Library results cover the checker calling convention, including map applied to the actual head lambda. The proofs follow argument evaluation, exception unwinding, the trap frame and the handler returning false. Bad heads and improper witness tails are rejected before the distinctness test. The unreachable partial-function branch in cc.distinct needs no external error function because a successful map produces a proper list.

## Scope and reproduction

The theorem starts at the ten KLambda definitions captured with Shen ps. Each build regenerates the capture from check32/check.shen and compares bytes. Reload checks the exported theorem shapes, store definition, parsed definition table, captured bytes, theory axioms, hypotheses and proof tags. ledger.json pins the results and dependencies. It extends the parent ledger without modifying the 32 specialization targets or certBound.

The Shen source compiler, fidelity of ps, native library implementations, SLJIT and file wrappers remain outside the theorem. The model executes in a closed environment with no asynchronous interruptions. It makes no finite stack or memory bound claim. The KLambda library models the checker operations on encoded data. Live Shen can prompt for tracing shen.map-h on improper lists. The live harness declines tracing and checks rejection. The Búri handler is silent. These tests compare verdicts only.

The executable compiler driver proof covers successful evaluations in its supported fragment. The checker proof establishes that the calls it actually makes satisfy those premises. The source program is data to the checker and can contain the higher-order forms allowed by specWF.
