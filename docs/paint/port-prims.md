# Paint: port primitives wired into `jit_rules`, hash in KL

Draft only (2026-12-05, branch `r3/paint-port-prims`). A real attempt, not a
claim: nothing here is measured, audited, or checked by `make prove` in this
session (no Rocq binary was available in the worktree shell), and downstream
files were deliberately not updated. Decision followed:
`docs/decisions/p2-answers-verbatim.md` item 1 (2026-11-10) — "Wire them,
hash in KL (Recommended)" for `jit_port_prims_proposed`, which the study put
at 564 definitions at stake (that number is the file's, not re-derived here).

## What was written (`rocq/JitProfile.v` only)

- `jit_rules`' last field changed from `(fun _ => None)` to
  `(jit_port_prims_proposed kl_hash)`. All 18 candidates (14 core + `hash`,
  `dict-find`, `dict-put`, `dict-remove`) are now the port primitives of
  `jit_rules`; the 17+2 residual operators in `jit_port_prims_residual` still
  get `None`, hence still raise `XUndefinedFun`. `jit_rules` keeps its
  `(sealed : list name)` shape — `kl_hash` is a definition, not a new
  parameter — so call sites do not change shape.
- `kl_hash_go` / `kl_hash`: a KL transcription of `JitBytecode.hash_go`
  (`sj_hash`). Same fuel 300, budget 256 (decrement-first, negative stops),
  `mix`/`u64`/`special_word` reused from `JitBytecode`, pair seed 112 with
  the 300-bounded walk, vector seed 118, missing vector cell giving 0.
  Mapping: `VPair`→`VCons`, bytecode `VVec` (positive key into a tree heap)
  → KL `VVec` (nat into `list (list value)`), `VFix`→`NInt`, `VReal`→
  `NFloat` via `JitFloat.to_Z_exact`, `VSym` (positive, via `text_of_sym`)
  → the KL name text itself, `VExn`→10, `VStream`→9, closures→80. KL has no
  byte-buffer or Prolog-variable value, so `VBytes`/`VPvar`/`VCleared` cases
  have no counterpart; `VPartial` is given the closure word 80 as a sketch
  only.
- The gate theorem `jit_port_prims_off` (proved, `port_prim … = None`) was
  removed and replaced by `jit_port_prims_wired`. That is a supersession by
  the decision, not a weakening: the old statement is false once wired.
  New proved-by-`reflexivity` sketches: `kl_hash_int`, `kl_hash_nil`,
  `kl_hash_go_spent`.

## What is Admitted, and why

- `kl_hash_eq_compat` — **Admitted**. Gap: hash must be consistent with `=`
  (the "hash" deviation row), but the text leaf is not XXH3 (see below) and
  there is no budget/walk correspondence lemma between `kl_hash_go` and
  `kl_eq_r`.

No other `Admitted` was added, and no axiom. One gap is intentionally *not*
stated as an Admitted in this file: `rule_param` for the wired rules (what
`JitKRefPrim.port_compat_of` will require, in particular hash invariance
under the world's bijection for `shen-jit.hash` and the three dict rules).
Its statement needs `JitKRef`'s `VRel`/`SRel`, which `JitProfile` cannot
import.

## Largest gap

The text leaf. The runtime's leaf is XXH3_64bits (`JitBytecode`'s `e_hash`,
a parameter there); no XXH3 is defined in Rocq in this repo. `kl_text_hash_draft`
is a plainly-wrong placeholder fold (`mix` over the bytes from a fixed seed),
present only so the wiring typechecks. Until a real `XXH3_64bits : text -> Z`
is written (or taken as an explicit parameter), every string/symbol hash —
and therefore every dictionary bucket index — differs from the binary, and
`kl_hash` is a transcription of `hash_go`'s *structure*, not of its values.

## Expected downstream breakage (not fixed here)

`JitKRefBase.jit_port_prim_none`, `JitKRefPrim.port_param_jit` (vacuous
before), `JitKRefPrim`'s file header, `Audit_Jit.v`'s assumption prints,
`tests/shen-jit/stage0_residuals.py`'s "unwired" wording, the
`ShenJitPortPrimsWired` mutant in `tests/mutate-shen-jit.py` (it expects
`jit_port_prims_off` to exist and fail under mutation), and obligation
OB-JIT-PORT-PRIMS in `spec/obligations.json` (not edited, per instructions).
The real next step is `rule_param` per wired rule in `JitKRefPrim`, with the
hash rules waiting on the XXH3 leaf and the bijection-invariance lemma.
