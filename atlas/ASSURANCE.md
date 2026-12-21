# Atlas assurance report
 
This document covers the original bounded model and certificate checker. See [PROOFS.md](PROOFS.md) for subsequent unbounded model and source-level proof results.


The release contains a hand-written Maude model and an independently implemented translation validator. They answer different questions. The model checks Raft safety in a finite abstraction. The validator checks that generated equations implement their specialization inputs, assuming the core semantics described below. Neither result implies that an arbitrary running cluster is safe.

## Reproduce

Run from the extracted atlas directory. The offline certificate path uses Python 3.11+ and sha256sum. It needs no Shen/JIT installation, OTP, Maude, HOL4 or network.

```sh
sha256sum --quiet -c SHA256SUMS
./verify
```

For the combined checks use Linux x86-64 with glibc and Maude 3.5.1. Point MAUDE at the executable in its distribution directory, with prelude.maude and model-checker.maude alongside it.

```sh
MAUDE=/absolute/path/to/maude ./assure
```

For a complete rebuild use the README prerequisites plus unzip, erlc, OTP 27 and libz3 (libz3-4 on Debian). Run ./bootstrap then ./check. The bootstrap installs pinned tools locally. Model outputs overwrite the logs under results. Check release hashes before running tests. Read and trust the checker and the reference inputs independently of the archive's integrity manifest.

## Independent model

model/raft.maude has no dependency on the Shen program, generated code, or optimizer. It uses unordered node configurations and rewrite rules. A node has persistent term, vote, log and committed prefix, plus volatile role and a pending positive reply. A new campaign self-votes. One distinct peer completes a majority. Since the only possible threshold is one external vote, one bit can represent positive replies. A single role or term change invalidates the pending reply. Failure is an atomic crash and restart that preserves durable state.

The explicit bounds are three voters, terms zero through two, one appended entry on each successful election and at most two entries. Logs are empty, A, B or AB. A and B correspond to the term-one and term-two leader no-ops. Orders and prefixes are modeled separately from the implementation's newest-first lists. No client command overwrites or storage faults occur inside this model. Term observation abstracts higher-term traffic. Delivery may be postponed indefinitely. The model allows repeated delivery, reply loss and arbitrary restarts. There is no fairness or progress claim.

model/delay.maude adds one saved broadcast alongside ordinary traffic. The snapshot can be lost, delayed across a restart, delivered to either follower after later traffic or delivered repeatedly. Stale terms stutter. A positive response counts only in the original term and role.

| Check | Meaning |
|---|---|
| uniqueLeader | Historical elected identity never conflicts within either term, including after crashes |
| agreement | All historical commit prefixes are comparable |
| complete | The term-two leader log contains the global committed prefix, including a later term-one commit |
| localSafe | Each local commit is a prefix of both its local log and the historical global commit |

An exhaustive search counted **21,590** reachable base states and **160,634** extended states, including the base behavior. Maude returned true for each base invariant and their conjunction in the delayed model. The two counterexamples in results/maude.log are intentional witnesses against claims that a two-entry commit and a leadership change after committing are unreachable. The replay in witness.py maps both finite prefixes to three closed Shen reducers. It checks term, vote, role, exact no-op log and committed prefix at each step. The two traces have 24 and 25 transitions. The replay uses abstract term observations and coalesced responses. It establishes correspondence on those traces only.

model/run.py also runs three mutants. Allowing double voting and forgetting a durable vote on restart each break election safety. Removing log freshness breaks leader completeness. Full Maude counterexamples are saved in results/double-vote.log, volatile-vote.log and stale-leader.log. The driver rejects warnings, missing results and unexpected answers.

## Equivalence certificates

proof/stages.shen serializes evidence from the online specializer's actual residual graph. Each .cert file gives a version, entry symbol and rows of the form (residual-name (source-function argument-patterns) ordered-call-targets). A hole accepts any value. A q pattern specifies a known value. A shape requires a pair with two component patterns. The evidence is separate from diagnostic .trace files. It is independent of whether a call was discovered by driving, folding or generalization.

| Application | Checked source | Fixed argument | Equations |
|---|---|---|---:|
| Third projection | online.core | online.core | 1,709 |
| Second projection | online.core | system.core | 1,757 |
| First projection, fast, compat, hosts | system.core | Each member's profile | 342 |
| First projection, five | system.core | Each member's profile | 230 |
| First projection, seven | system.core | Each member's profile | 357 |

In total ./verify checks 4,395 equations across 23 certificates, including 21 member specializations. The generator and compiler are checked against their direct specialization obligations. ./check additionally runs the three stages in separate Shen processes and compares generated results with direct specialization. The output of each compiler stage must pass validation before the pipeline advances. The generator itself still installs definitions while producing them. Only the offline checker avoids executing generated code.

### What the checker establishes

The intended relation for a row is that applying its source function to inputs satisfying its patterns has the same observations as applying the residual function to the dynamic arguments in order. Observations include the returned data and ordered handler calls under the same handler behavior. For a returned closure the relation is on applications to related arguments. The discharged obligations are local.

1. Require the designated root to be main specialized to the separately supplied static input and one unknown argument. Require a closed set of reachable definitions.
2. Reconstruct each body from the source under its row assumptions. Substitute known values with lexical binding preserved. Project a known pair component only through a safe parameter path. Fold checked data operations and known Boolean branches. Preserve unproven branches.
3. At each source call consume a certificate edge. Check the source callee and require every actual argument fact to imply its target pattern. Only a justified constant can disappear. A dynamic pair stays strict even when its shape is known. This checks generalized and recursive calls without trusting the whistle heuristic.
4. Preserve lambdas, applications, perform, sequencing and dynamic evaluation order. Check the exact KLambda body and the corresponding canonical Shen eval-kl wrapper. For a member also check that its empty-frame branch returns the saved plan.
5. Reject missing, extra or unreachable code. proof/negative.py corrupts inputs, edges, programs and effects. One mutation changes an unused constant in a callee whose body still matches. The caller fails the edge obligation. See results/rejections.log.

The argument for recursive rows is induction over finite evaluations in each direction. Each cyclic reference must correspond to a real source call whose arguments meet the next row's assumptions. Checking the leaf operations and preserving strict evaluation rules are essential. No termination or resource bound follows from this argument.

### Trust boundary

This is a small executable validator, with an informal soundness argument. The validator itself has no machine-checked soundness theorem. Its reference is the pinned expanded core in out/online.core and out/system.core plus the selected profile. proof/inputs.sha256 detects drift in these files and their Shen sources. Expansion, the interpretation of core forms, lexical binding, data-only equality, exact small-integer arithmetic, strict KLambda evaluation and the nova.invoke and nova.perform contracts remain assumptions. The checker is designed for the packaged core fragment, with ordinary data, proper lists and opaque closures. Arbitrary Shen macros, errors from resource exhaustion and host-specific observations are outside the claim.

The independent model does not prove the Shen source refines Raft for every trace. Neither checker proves the Erlang host, WAL durability, networking, JIT, executable binary or machine code correct. The live fault tests and earlier benchmarks are separate empirical evidence. No buri or HOL4 build is required.
