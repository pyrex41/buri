open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory;
open HeapTheory;
val _ = new_theory "ClosureRows";
(* Only named edges may cite N. Lambda bodies must have a finite
   structural derivation under their actual captured slots. *)
Inductive shape:
[~value:]
  leaf l a = SOME v ∧ leaf r b = SOME v ⇒ shape p q N l a r b
[~pair:]
  shape p q N l a r b ∧ shape p q N l c r d ⇒
  shape p q N l (More a c) r (More b d)
[~prim:]
  shape p q N l a r b ⇒ shape p q N l (Prim k a) r (Prim k b)
[~seq:]
  shape p q N l a r b ∧ shape p q N l c r d ⇒
  shape p q N l (SeqK a c) r (SeqK b d)
[~branch:]
  shape p q N l g r h ∧ shape p q N l a r b ∧ shape p q N l c r d ⇒
  shape p q N l (IfK g a c) r (IfK h b d)
[~localK:]
  shape p q N l a r b ∧ (∀v. shape p q N ((i,v)::l) c ((j,v)::r) d) ⇒
  shape p q N l (Local i a c) r (Local j b d)
[~lambda:]
  ((captures (SOME binder) a l = []) ⇔ (captures (SOME binder) b r = [])) ∧
  (∀x. shape p q N ((binder,x)::captures (SOME binder) a l) a
                   ((binder,x)::captures (SOME binder) b r) b) ⇒
  shape p q N l (Lam site (SOME binder) a) r (Lam site (SOME binder) b)
[~thunk:]
  ((captures NONE a l = []) ⇔ (captures NONE b r = [])) ∧
  shape p q N (captures NONE a l) a (captures NONE b r) b ⇒
  shape p q N l (Lam site NONE a) r (Lam site NONE b)
[~invoke:]
  shape p q N l a r b ∧ shape p q N l c r d ⇒
  shape p q N l (Invoke a c) r (Invoke b d)
[~handleK:]
  shape p q N l a r b ∧ shape p q N l c r d ⇒
  shape p q N l (Trap a c) r (Trap b d)
[~call:]
  ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
  LENGTH xs = LENGTH ys ∧ shape p q N l args r rest ∧
  (∀vs. LENGTH vs = LENGTH xs ⇒ N (ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
  shape p q N l (Named i args) r (Named j rest)
[~fix:]
  ALOOKUP p i = SOME ([u],a) ∧ ALOOKUP q j = SOME ([],b) ∧
  leaf l x = SOME s ∧ N [(u,s)] a [] b ∧ cold q b ⇒
  shape p q N l (Named i (More x (Lit Nil))) r (Named j (Lit Nil))
End

Definition covered_def:
  covered p q N ⇔ ∀l a r b. N l a r b ⇒ shape p q N l a r b
End
Theorem shape_derivation:
  ∀l a r b. shape p q N l a r b ⇒
    covered p q N ⇒ derives p q (shape p q N) l a r b
Proof
  ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’] shape_strongind) >> rpt conj_tac >>
  rpt strip_tac >> fs [covered_def] >>
  FIRST [irule derives_pair,irule derives_seq,irule derives_prim,
         irule derives_branch,irule derives_localK,irule derives_lambda,
         irule derives_invoke,irule derives_handleK,irule derives_fix,
         irule derives_call,irule derives_value] >>
  fs [allocOK_def,opens_def] >>
  metis_tac []
QED
Theorem shape_sealed:
  covered p q N ⇒ sealed p q (shape p q N)
Proof
  metis_tac [sealed_def,shape_derivation]
QED
Theorem symbolic_row:
  covered p q N ⇒
  ∀l a r b. shape p q N l a r b ⇒ ∀n. sim (shape p q N) p q n l a r b
Proof
  metis_tac [guarded_induction,shape_sealed,shape_derivation]
QED
Theorem indirect_call:
  covered p q N ⇒ ∀n. enterSim (shape p q N) p q n
Proof
  metis_tac [guarded_induction,shape_sealed]
QED
val _ = export_theory();




