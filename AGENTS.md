# Búri engineering contract

Build language implementation correctness, not a relabelled test suite.

- Executable semantics, certificate construction, and port adapters live in
  Shen. HOL4 is the proof authority for the migration and production Shen-JIT.
  Keep Rocq for historical replay and assumption audits until independently
  verified migration parity. Apply G1 per dependency closure for local
  production model proofs as in docs/shen-jit/scoped-proofs.md. Keep
  global G1 statement coverage and independent
  semantic review for historical discharge and final qualification. Shell/Python may
  orchestrate processes and package bytes; they must not decide theorem validity.
- Keep proof search outside the acceptance kernel. Evidence is inert data.
- Bind every claim to its exact theory, source, dependencies, and assumptions.
- Never add an axiom or weaken a theorem to turn a failed proof green.
- A ground derivation, sampled agreement, and a universally quantified theorem
  are different evidence kinds. Reports must retain that distinction.
- Unknown, unsupported, exhausted resources, and rejected evidence are distinct.
- Preserve left-to-right evaluation, lexical scope, exceptions, and numeric
  semantics explicitly; never infer them from agreement between two programs.
- A theorem about the reference compiler is not a theorem about Shen-Scheme.
- Run `make test` and `make prove`. Run `make conformance` when changing the
  reference evaluator, port adapter, or primitive contracts.
- Keep the proof kernel small. No arbitrary loading/eval in artifact checkers.
- Update docs/STATUS.md whenever the proven boundary changes.

## Version control with Jujutsu

- Prefer `jj` for day-to-day version control. Use Nix to install or upgrade to the latest stable Jujutsu release.
- Use a fresh colocated clone for initial adoption (`jj git clone --colocate URL DEST`). In an existing clean, standalone Git checkout, `jj git init --colocate` adds Jujutsu when adopting it. Check the checkout before initializing and coordinate before converting a shared or active checkout.
- Use `jj status`, `jj diff`, and `jj log` to inspect work. The working copy is the mutable change `@`. Describe it with `jj describe` and use `jj new` to start the next change.
- Use bookmarks for remote branches and `jj git fetch` and `jj git push --bookmark NAME` to sync. Follow repo-specific Git requirements and keep Git for integrations and workflows that require it.
