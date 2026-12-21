# First Futamura projection

HOL4 proves Atlas30.futamura_first in manifest v17. The stronger all_programs_first theorem derives admission internally. public_first specializes it to every successful publicO result.

## Why the output predicate changed

The original v16 target requires specWF on the emitted residual. That predicate decodes a symbol-named source table and requires a binary entry. Every nonempty source table ends with a symbol key. The actual online driver ends its residual with a structured root key. residual_disjoint proves the two formats disjoint for every well-formed source run. source_target_false uses the accepted recursive interpreter below to refute the exact old statement after binding its open interfaces. The fresh-session audit compares this conclusion with the negated v16 manifest term.

Only the output predicate changes in #30. No encoder wraps the result or converts it back to source. No checker, driver, observation or previous result changes. The new residualWF inspects the emitted record list. It requires unique keys, realizable patterns, distinct original formal names with matching arity, exactly pruned formal lists, a successful scan of every body with all dispatch targets present, a present entry key, distinct lowered labels and a unary entry lookup. This is structural well-formedness. The scan alone does not validate arbitrary hand-written body semantics. For the exact generated result specialization_exact additionally proves specCheck, including issued derivations, alignment and site resolution, and the existing check_implies_closedBound applies.

## Interfaces and scope

* specInterpreter covers every allocationWF binary source. Its first datum selects a program, its second supplies dynamic input. This convention treats any such binary program as defining a partial language. It makes no claim that every binary program implements an independently specified external language.
* specAdmissible verifies that the source entry binds two distinct formals and that calling it with this program and any input agrees at every clock with evaluating its body in that environment. interpreter_admissibility proves this for every datum, independently of the specializer. Malformed object-language data may raise a fault or diverge.
* specS denotes the unique emitted table by HOL choice on specOnline. specialization_exact proves it is precisely the driver's answer on the entire interpreter domain. Outside that domain no behavior is claimed. There is no executable fallback.
* The observational conclusion is unchanged from #29, including arbitrary adaptive calls, closure identity and prefixes emitted during divergence. For concrete pure interpreters, pure_interpreter_transfer also transfers an eventual exact source result to the residual and excludes any different completed result.

## A recursive interpreter with independent semantics

pathSource is a parsed public program. A finite list of booleans encodes selector instructions. True takes the head of a pair and false takes its tail. The empty program returns its input. Selecting from a non-pair faults with that datum. selectPath defines this meaning independently of evalK and the driver.

HOL4 computes frontend acceptance. Induction proves the source yields exactly the specified status with its initial world at every clock of at least twice the program length plus six. path_compilation_correct proves the specialized residual eventually yields the same status with no events and every completed clock agrees. The two clocks are independent. This holds for all finite instruction lists and all input data.

## Reproduction and remaining work

From the archive root inside atlas, with HOL4 available, run

```sh
sha256sum -c SHA256SUMS
./finish27/bootstrap
./finish30/run
```

With #29 built, only the last command is needed. The recorded run reused existing dependencies in hol/dev via ATLAS_HOL_BUILD. A fresh session checked #27–30 against the manifest, including hypotheses, free variables, theorem tags and local axioms. Earlier statuses are inherited. With Shen/JIT v0.21 under JIT_ROOT, run python3 audit27/live.py and ./contracts-live.

The live projection tests are separate from proving the host runtime corresponds to the HOL model. #31 and #32 remain unchanged and open. Both still apply source well-formedness to emitted tables. Exact self-application will need to address that mismatch and establish the artifact representation and production relation.
