# Source correspondence for the Atlas checker

This is fixed-instance translation validation of the ten definitions from
`cc.pattern` through `cc.verify`. It reuses Búri's KLambda parser, values,
control machine and run function. No Búri or certBound definition changes.
The small surface reader is specific to the checker fragment. In particular,
it preserves the difference between list patterns and function calls.

## Replay

Use the same HOL4, Poly/ML and Shen JIT 0.21 environment as native32.
Start at the Atlas root with HOLDIR and JIT_ROOT set and HOL4 on PATH.
On a clean extraction first run `./finish27/bootstrap` to materialize the
older proof dependencies. Then run `./source32/run`. The parent execution
proof is built if needed. For the independent frontend and Búri installation
checks alone the following commands work without the older Atlas proofs.

```bash
./source32/live
./source32/build
./source32/parse
./source32/execution
./source32/reload
python3 -B source32/mutations.py
```

The ledger is an addendum to native32. The normal run checks its pins.
Regeneration via `python3 -B source32/ledger.py --record` is a deliberate
review action after a successful replay. See results/hol.txt for the
reloaded statements. The seven upstream HOL files pinned in buri32 were
also compared against Búri df7e6f01f3e4af0130632f12c9de0d9ff6f1e3f0.

## What crosses the boundary

1. The HOL constant shenFile contains the full bytes of check32/check.shen.
   The selected half-open span [437,1728) excludes binding, boot, tape
   reconstruction and file wrappers. The ledger checks both delimiters.
   The compiler takes only the selected bytes. It does not read the KL
   reference, use a host substitution oracle or return the reference on
   failure. Parsing, pattern tests, repeated-variable guards, projections,
   ordered clauses, nesting of boolean forms, list construction, references
   and handler binding are computed inside HOL. The argument-name schedule,
   three local names and the two curried external calls are specific to this
   load context. Freshness is checked against every source atom. A depth
   guard returns NONE on exhaustion. The concrete equation proves success.
2. In a fresh stock process observe reads ps after ordinary loading. In a
   second process observe.kl records the result of shen.shen->kl-h and the
   value passed to eval-kl. It mirrors the unannotated definition path and
   records metadata. It is an instrumented replay, not a trace extracted
   from inside the stock binary. HOL compares the compiler's 3,009 output
   bytes with the direct translation, controlled ps, stock ps and the
   existing replay32 capture. All agree exactly.
3. The stock compiler records pre-factorization KL in ps. The captured
   eval-kl argument has 3,401 bytes. The two factored observations compare
   modulo scoped let renaming, including the fresh Select and GoTo names.
   The checker entry agrees exactly even as a Búri AST. Other bodies differ.
   parsed_bindings checks bound variables, uppercase symbol mistakes and
   binder freshness on both Búri trees. Its depth limit is a rejecting
   structural check on these two fixed inputs.
4. AtlasSourceParse reuses the wire decoder from replay32/native.sml and
   the upstream Búri parser. AtlasSourceExecution proves the actual defun
   transitions. It also proves the table convention by reverse installation
   since install_fun prepends. source_run compares executions at every
   fuel value with arbitrary library prefix, environment and continuation.
   AtlasSourceLink uses the original AtlasKLReplay parser constants directly
   and connects the source-derived table to the original AtlasNative store.
   Acceptance retains allocationWF, an unlimited modeled stack and the
   existential history tape. Disconnected valid rows can require explicit
   witnesses.

## Limits and tests

The HOL compiler is an independent translation validator for one block.
The host binary, capture IO and serializer remain outside HOL. There is no
universal theorem about the implementation of shen.shen->kl-h. The stock
optimizer's helper rewrites and the native implementation of library calls
remain separate semantic obligations. No theorem here identifies PS with
optimized execution. Native machine code and physical resource limits remain
outside this proof.

Live tests run the stock loader and two separate direct installation
experiments. Each direct run checks a byte-exact read/print round trip and
executes the existing test suite with the selected ten definitions. A failed
comparison aborts. The mutation suite checks a local alpha rename, changed
exception result, changed lexical reference and rejection of an unbound
reference by the HOL compiler. Only the edited lexical-reference test needs
a token renaming because the JIT creates one more temporary. This adjustment
is checked separately and never used on the original source.
