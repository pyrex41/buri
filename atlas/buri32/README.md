# AtlasBuri

This directory connects the AtlasShen importer to [Búri at a6e7fa78](https://github.com/pyrex41/buri/tree/a6e7fa782e41fea384046ccdb55ce948fa251121/hol4). The seven original HOL sources in upstream/ come from that revision. pin.json records their Git object IDs. The previous Atlas ledgers and certBound remain unchanged.

## Replay

From the Atlas root with the existing HOL4 and Shen JIT toolchain, set HOLDIR to the HOL checkout and JIT_ROOT to the directory containing build/shen-jit. Run `./buri32/run` for the entire chain. With AtlasShen already built, `./buri32/build && ./buri32/reload` replays just this theory. Ledger verification also requires the live logs produced by run. See results/hol.txt for exported conclusions and ledger.json for the regression evidence and source digests.

The build checks upstream SHA-256 digests and prepares copies in the HOL build directory. It removes a conflicting parser rule for refines and omits trailing goal inventories beginning at val goals. These inventories report unproved statements as UNKNOWN. Their statements are never used as theorems. No machine definition is edited. The reload checks the eight new theories for local axioms and checks all exported results for hypotheses, free variables and tags. Four principal conclusions are also checked against independent quotations.

## The execution boundary

The bridge is a staged compiler. Its input is the AtlasShen checker model derived from check32/check.shen. Given the allocation-classified source p, static datum s, raw history tape w and Atlas replay clock n, bodyB produces a Búri KLambda expression. It does not receive the candidate residual r or derivation d. Those two values first enter the machine as runtime variables in inputsB.

1. Staging decodes the tape, evaluates source key and history validity and prepares the imported selector and collector calls using the Atlas clock. It constructs the expected row and proof lists. The row inversion theorem proves that replaying the collector on the selected body is sufficient because an accepted supplied body must coincide with it.
2. The generated KLambda code checks the tape round trip, key uniqueness, root presence, selected item equality, dispatch coverage and exact equality of both runtime inputs. It uses EIf, ECall, EVar and literal constructors. There is no retry path. A malformed tape cannot yield machine acceptance.
3. The operational proof follows the actual Búri next function through argument frames, primitive calls and branches. It proves silent paths with the original continuation and store restored. raw_execution gives the exact run verdict for every machine fuel. Below a finite threshold the verdict is VExhausted with an empty trace. At or above the threshold it is the Boolean returned by exec_verify, again with an empty trace.

The two clocks are distinct. Insufficient Atlas replay fuel may cause exec_verify to return false. Treat that as failure to establish acceptance. Machine exhaustion remains VExhausted. The theorem buri_closedBound proves every successful execution has a well-encoded tape, successful replay calls and a closed certBound graph. The theorem online_acceptance derives witnesses from the existing graph walk for modeled driver outputs. The more general buri_specCheck still quantifies witnesses because disconnected valid graphs need not be discoverable by the walk.

## Assumptions and limits

The equivalence uses allocationWF. The pointwise operational theorem uses specWF. abiB requires no stack limit and the cons and equality primitives at internal name codes [0] and [1]. storeB and abi_inhabited exhibit such an environment. The machine runs without external interruption. Equality uses a tagged data encoding with integer numbers, singleton symbol IDs and inert procedure IDs represented as singleton strings. This does not model execution of procedures stored in a certificate or compare native closures.

The compiler produces formal KLambda syntax. It does not compile the selector or collector themselves to KLambda. It preserves the trusted restricted importer, host staging and data encoding boundary. No claim about native JIT code, SLJIT, unbounded physical resources, or the correctness of a source parser follows. The live projection tests are separate from the HOL proof.
