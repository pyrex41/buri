# AArch64 spike object recovery

Run in an empty staging directory containing build.sh, query.sh and spike-index.py.
Set REPO to the repository root, W to the retained Part B directory with
buri/BuriArmAdds.vo and siblings, ARM819_ENV to the in-image environment
path and IMAGE to the existing amd64 image ID. Staging defaults point at
the original retained files on this host.

```sh
sh build.sh >build.log 2>&1 && sh query.sh >query.log 2>&1
python3 -B spike-index.py b --root "$REPO" --queries queries | cmp - spike-819.jsonl
```

The scripts compile unmodified copies of the four .v sources using the
BuriArm namespace from the historical spike. The index checks the source
hashes, all four reused object hashes, compiler statuses, glob module names,
and request and log manifests. It retains the original qualified
Print Assumptions observations independently of the inspection transcripts.
Probe.v records diagnostic decoding attempts. It contains anonymous Goal
commands and no source Print Assumptions requests. Its query covers the
declarations identified by the glob. Preserve this distinction in the queue.

This replay covers object and declaration capture only. It omits the
spike's assembler binding, one-bit mutations and coqchk. It makes no
claim about instruction fetch from stored bytes or the current release.

## Capture scope

The globs contain 54 entries. The four inspection scripts request a Check and
Print Assumptions for each of 30 def and 22 prf entries. All 22 prf entries
also have Print All Dependencies. The notation SEE_guard and abbreviation
Req4 are retained as glob data only. Eight of the def entries are generated
names for the anonymous Probe goals (Unnamed_thm and Unnamed_thm0 to
Unnamed_thm6). These have no literal source name at the recorded span.
They show existence of a decoder result, with no claim about what that
result is. They have no Print All Dependencies in the standard query.

The source programs themselves contain 21 Print Assumptions requests.
BuriJitMem omits sexec_one_event. Seven Mem and two Models source reports
are closed. Eight Words and four Models source reports disclose
ClassicalDedekindReals.sig_forall_dec, ClassicalDedekindReals.sig_not_dec
and FunctionalExtensionality.functional_extensionality_dep.

The separate inspection transcript for sexec_one_event reports a closed
context. Each generated Probe goal discloses the same three assumptions as
the decoder theorems. Keep these inspection results separate from the
source requests above.

## Environment used here

The container ran Coq 8.19.0 compiled with OCaml 4.14.4, image ID
sha256:22b97492bf85408e99acab7fb793bc63cfbf461b848c29658be6a4d82c504626.
The first run's shell wrapper changed during execution. Its outer shell
failed after all four coqc statuses had been written. The repeat directory
uses the final wrapper from start to finish.

The repeat exited 0. All four sources, objects, globs, request files, raw
query outputs and query manifests matched byte for byte. The final
spike-819.jsonl and the independently reindexed repeat both hash to
6bad58055fa88f4b5b48ea3b0f70d2b840cac1b95af83a9822d23f75652aa2d4.
