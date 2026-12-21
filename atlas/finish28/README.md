# Unconditional certificate issuance

The active proof manifest is `manifest/v15/targets.json`. Its companion `ledger.json` records the domain correction. The frozen v14 files remain intact. This run rechecked #27 and #28. The earlier 26 statuses are inherited.

## What the kernel established

For every allocation-correct input program and every static datum, there is a unique pair of residual rows and certificate data produced by the embedded onlineV3 driver. That pair satisfies specCheck. No assumption about termination, row alignment, graph closure or checker success is supplied by the caller. The theorem also holds directly for every parsed definition list accepted by publicO.

The only proposition change from v14 to v15 is the premise of #28. The original specWF checks syntax, arity and scope. The new allocationWF requires specWF and the existing rowM check on every input definition. This inspects the source allocation annotations before specialization. It does not inspect outputs or restrict static inputs. The proof reuses the #27 lowering induction and replaces the public frontend admission step with the allocation check. It covers directly supplied IR satisfying this predicate as well as all publicO outputs. The public inclusion is proved separately by public_allocationWF.

## Why the change is necessary

The raw program sourceL (Sym 901) returns a lambda with parameter 57 whose body reads outer parameter 113. Its annotation incorrectly requests shared allocation. Specialization replaces the capture by a literal. The resulting linked graph fails closedBound. HOL4 proves this for the actual sourceO and targetO readers. No choice of a checker implying closedBound on this link can make the old universal proposition true. The exported raw_issuance_false theorem is compared with the negation of the original v14 text after resolving specCheck.

The driver still produces a unique structural bundle with issued row derivations for all specWF programs, including this counterexample. The separate raw_structural_issuance theorem preserves that guarantee. No invalid raw input is repaired, redirected or silently treated as a certificate success.

## Trust boundary

The previous specCheck name was an open interface. The new HOL predicate conjoins alignedRowsO, specUniqueTargets, specSitesResolved and specEntry. It requires paired rows and evidence with issued and aligned derivations. check_implies_closedBound derives the original certBound graph obligation from acceptance alone. specCheck does not assume whole-program specOnline or closedBound. The reused row predicates include embedded subroutine executions, histories and existential derivation witnesses. A separate executable decision procedure for this proposition remains unproved.

The result concerns the HOL model of the parsed frontend, embedded onlineV3 and linkO. Runtime correspondence, observation equivalence and exact self-application theorems remain separate. #29 still quantifies over raw specWF, so its issuance conjunct already conflicts with the counterexample. Its statement and #30–32 are unchanged.

## Replay

From a fresh extraction with a full HOL4 installation on PATH, run the following commands from the Atlas root.

```sh
./finish27/bootstrap
./finish28/run
```

With the #27 dependencies already built, use just the second command. It validates manifest pins, builds Atlas28, then reloads the results in a new HOL session. The audit checks the exact statements, lack of extra hypotheses, closed terms, theorem tags and absence of local theory axioms. The checked output is in `finish28/results/kernel.log`. The recorded build reused the split directories from #27 with ATLAS_HOL_BUILD=hol/dev. A full clean bootstrap was not repeated.

For live tests with Shen/JIT v0.21, set JIT_ROOT to a directory containing build/shen-jit and run `./contracts-live` and `python3 audit27/live.py`. These checks include byte comparisons across all three projections and finite differential cases.
