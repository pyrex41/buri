# FunRel locality (round 3b, decision note 10 Nov)

## Statement in prose

`JitLowerStep.FunRel s m` relates a whole store to a whole bytecode machine:
every user definition in `gfuns s` must have closure code in the machine that
`CompFn` accepts for that definition's body, every name absent from the store
must have no closure in the machine, and the store's primitive entries must
agree with `prim_of_name` in both directions. As stated, validating one
definition against that relation requires re-establishing facts about every
other definition in the store, including ones it never calls.

The locality claim is that this coupling is presentational, not real: a
definition validates when its own callees do. Formally, in
`rocq/JitFunRelLocality.v`:

- `FunRelOn ns s m` is the four `FunRel` clauses restricted to names in `ns`.
- `FunEntry f s m` is `FunRelOn [f] s m`: the check at one name.
- A callee set validates exactly when each of its members validates on its
  own, and the whole-store relation is exactly all of the per-name checks.
- `FunRelOn ns` depends on the store only through `lookup` of names in `ns`
  in `gfuns`, and on the machine only through `m_gfun` and `m_heap`.
- Therefore one more definition can be added: if `ns` validates in `s`, the
  callees' bindings are unchanged in `s'`, and `f`'s own binding in `s'` has
  `f`'s own code witness in the machine (closure in `m_gfun`, code object in
  `m_heap`, right arity, no entry point, `CompFn` for `f`'s parameters and
  body), then `f :: ns` validates in `s'`. No hypothesis mentions any name
  outside `f :: ns`; unrelated definitions may be absent, unvalidated, or
  redefined. The `defun`-shaped form conses the new binding onto `gfuns`.

## What is proved

All in `rocq/JitFunRelLocality.v`, each ending in `Qed` (uncompiled draft, see
the status note at the end), no axioms:

| Theorem | What it says |
| --- | --- |
| `FunRelOn_mono` | `FunRelOn` shrinks with the callee set. |
| `FunRelOn_of_FunRel` | A global `FunRel` restricts to any callee set. |
| `FunRelOn_of_singletons` | Per-member singleton checks assemble into `FunRelOn ns`. |
| `FunRelOn_cons` | One entry plus a validating set gives the consed set. |
| `FunRel_of_singletons` | Singleton checks at every name assemble into `FunRel`. |
| `FunRel_singletons_iff` | `FunRel s m` iff every name passes its singleton check. |
| `FunRelOn_store_ext` | Changing bindings outside `ns` does not affect `FunRelOn ns`. |
| `FunRelOn_machine_ext` | Machines agreeing on `m_gfun`/`m_heap` agree on `FunRelOn ns`. |
| `ComOn_of_Com`, `Com_of_ComOn_singletons` | The same restriction/assembly for `Com` (no handlers plus `FunRel`). |
| `FunEntry_user` | A user definition validates from its own code witness alone, provided it does not shadow a primitive name (`prim_of_name f = None`). |
| `FunEntry_prim`, `FunEntry_none` | The primitive and absent-name singleton checks. |
| `FunRelOn_add_user` | The headline extension lemma for a user definition (above). |
| `FunRelOn_add_prim` | The same extension for a primitive entry. |
| `FunRelOn_add_user_cons` | The extension for the store `defun` actually builds, consing `(f, FUser ps b)` onto `gfuns`; requires `f` not already in the callee set. |

The `prim_of_name f = None` side condition in the user cases is necessary, not
an artefact: if `f` were a primitive name, `fr_name` would demand
`lookup f (gfuns s) = Some (FPrim p)` where the store holds an `FUser`, so no
machine could satisfy `FunRel` for that store at `f` at all.

## What is Admitted

Nothing. The file contains no `Admitted`, no `Axiom`, and no
`Hypothesis`/`Variable` outside lemma binders, and it does not restate or
weaken `FunRel`, `Com`, or any existing theorem.

Scope limits (things this does not claim, rather than gaps in a proof):

- This is locality of the *relation*, not of a run: it does not show that
  adding a definition preserves `MS`, `sim`, or `preservation`. Those still
  take a global `Com`; composing them per-definition is later work that can
  now cite `FunRelOn_add_user` for the function-table part.
- The machine is fixed in the extension lemmas: the new definition's closure
  and code object must already be in `m_gfun`/`m_heap`. Extending the machine
  (allocating the closure) is a separate step; `FunRelOn_machine_ext` is the
  interface for replacing the machine by one that agrees on those tables or,
  combined with a future table-extension fact, extends them.
- Compilation status: DRAFT. This file was written without a local Rocq
  toolchain in the paint worktree, so it has **not** been compiled, and no
  compile or gate result is claimed for it. It is registered in
  `rocq/modules.d/70-jit.list` after `JitLowerStep`, so the next
  `make prove` / `scripts/prove` run will compile it (and will fail loudly if
  it does not). Do not cite it as proved until that run is green and
  `Print Assumptions` on its theorems reports closed.
