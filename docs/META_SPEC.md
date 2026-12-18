# Meta-spec handoff · 13 December 2026

This note refers to the local 651941d checkout. Reconcile the current
[Shen/JIT scope](SHEN-JIT.md) with ongoing work before choosing an obligation.
Búri owns the implementation theorem. Meta-spec can supply small examples and
negative controls without becoming a build dependency.

## Suggested first experiment

From the repository root consult `../meta-spec/shen-hol/bundle.py` and
`../meta-spec/research/evidence/hol-local-decoder.json`. The two source
mutations weaken join and statement binding. Both alter the normalized model
and admit a false claim on the corresponding JIT query. The original rejects both.
Python lowering and the runtime are still trusted in that experiment.

* Pick one definition such as cert.bind. Freeze the exact source, definition
  order, primitive semantics, JIT revision and bytecode bytes. Use a tiny
  inert fixture and record digests and tool versions here.
* Reuse the byte decoding approach in [EncoderSource](../rocq/EncoderSource.v)
  and [EncoderKLambda](../rocq/EncoderKLambda.v) where applicable. Establish
  the source-to-model relation inside Rocq. Keep proof construction in Shen
  and let an independent checker derive the claim from the bytes.
* Challenge the relation with swapped branches, wrong binding, truncated bytes
  and a stale source paired with an unchanged model. Distinguish malformed
  input, unsupported operations, exhaustion and semantic disagreement.
* Report separately the capture theorem, bytecode correspondence and execution
  on a concrete JIT binary. A successful replay does not close the native
  execution obligation. Preserve the existing test and proof gates.

No code or proof from the sibling is automatically admitted.
