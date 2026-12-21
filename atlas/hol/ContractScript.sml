open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;

val _=new_theory "Contract";
Datatype:
 claim = AnyV | ExactV datum | PairV claim claim
End
Datatype:
 evidence = UseC num claim | GiveC datum | BuildC bool evidence evidence
          | EventC evidence | ProjectC bool claim claim evidence | WeakenC evidence
End
Definition satC_def:
 (satC AnyV v ⇔ T) ∧ (satC (ExactV a) v ⇔ v = a) ∧
 (satC (PairV a b) v ⇔ ∃x y. v = Cell x y ∧ satC a x ∧ satC b y)
End
Definition keyC_def:
 (keyC AnyV = Sym 9) ∧ (keyC (ExactV x) = quoteD x) ∧
 (keyC (PairV p q) = shapeD (keyC p) (keyC q))
End
Definition resultC_def:
 (resultC (UseC i pat) = pat) ∧ (resultC (GiveC x) = ExactV x) ∧
 (resultC (BuildC flag a b) = PairV (resultC a) (resultC b)) ∧
 (resultC (EventC a) = AnyV) ∧
 (resultC (ProjectC left p q a) = if left then p else q) ∧
 (resultC (WeakenC a) = AnyV)
End
Definition codeC_def:
 (codeC (UseC i pat) = Var i) ∧ (codeC (GiveC x) = Lit x) ∧
 (codeC (BuildC flag a b) =
    if flag then Prim ConsK (More (codeC a) (More (codeC b) (Lit Nil)))
    else More (codeC a) (codeC b)) ∧
 (codeC (EventC a) = Prim PerformK (More (codeC a) (Lit Nil))) ∧
 (codeC (ProjectC left p q a) =
    Prim (if left then HdK else TlK) (More (codeC a) (Lit Nil))) ∧
 (codeC (WeakenC a) = codeC a)
End
Definition validC_def:
 (validC ctx (UseC i pat) ⇔ ALOOKUP ctx i = SOME pat) ∧
 (validC ctx (GiveC x) ⇔ T) ∧
 (validC ctx (BuildC flag a b) ⇔ validC ctx a ∧ validC ctx b) ∧
 (validC ctx (EventC a) ⇔ validC ctx a) ∧
 (validC ctx (ProjectC left p q a) ⇔ resultC a = PairV p q ∧ validC ctx a) ∧
 (validC ctx (WeakenC a) ⇔ validC ctx a)
End
Definition checkC_def:
 checkC ctx e post pf ⇔ validC ctx pf ∧ codeC pf = e ∧ resultC pf = post
End
Definition contextC_def:
 contextC (ctx:(num # claim) list) (l:envK) ⇔ ∀i c. ALOOKUP ctx i = SOME c ⇒
   ∃x. ALOOKUP l i = SOME x ∧ satC c x
End
Theorem matches_key:
 ∀c v. satC c v ⇒ holds (keyC c) v
Proof Induct >> simp [satC_def,keyC_def,holds_any,holds_literal] >> metis_tac [holds_pair]
QED
Theorem ok_next:
 nextK r f = (OK x,t) ⇒ ∃v w. r = (OK v,w) ∧ f v w = (OK x,t)
Proof Cases_on ‘r’ >> Cases_on ‘q’ >> simp [nextK_def]
QED
Theorem ok_more:
 ∀n w. evalK p n l (More a b) w = (OK v,t) ⇒
 ∃m x y h. v = Cell x y ∧ evalK p m l a w = (OK x,h) ∧ evalK p m l b h = (OK y,t)
Proof
 Cases >> simp [Once evalK_def] >> rpt strip_tac >>
 drule ok_next >> simp [] >> strip_tac >> drule ok_next >> simp [] >> metis_tac []
QED
Theorem ok_prim:
 ∀n w. evalK p n l (Prim opn a) w = (OK v,t) ⇒
 ∃m x h. evalK p m l a w = (OK x,h) ∧ stepK opn (argsK x) h = (OK v,t)
Proof
 Cases >> simp [Once evalK_def] >> rpt strip_tac >> drule ok_next >> simp [] >> metis_tac []
QED
Theorem ok_build:
 evalK p n l (if flag then Prim ConsK (More a (More b (Lit Nil))) else More a b) w = (OK v,t) ⇒
 ∃m k x y h u. v = Cell x y ∧ evalK p m l a w = (OK x,h) ∧ evalK p k l b h = (OK y,u)
Proof
 Cases_on ‘flag’ >> simp [] >> strip_tac
 >- (drule ok_prim >> strip_tac >> drule ok_more >> strip_tac >>
     qpat_x_assum ‘evalK _ _ _ (More b _) _ = _’ (strip_assume_tac o MATCH_MP (SPEC_ALL ok_more)) >>
     gvs [argsK_def] >> Cases_on ‘argsK y'’ >> gvs [stepK_def,bad_def] >> metis_tac [])
 >> metis_tac [ok_more]
QED

Theorem ok_litC:
 evalK p n l (Lit a) w = (OK v,t) ⇒ v = a
Proof Cases_on ‘n’ >> simp [evalK_def]
QED
Theorem projectionC:
 (∀m x h. evalK p m l a w = (OK x,h) ⇒ satC (PairV c d) x) ∧
 evalK p n l (Prim (if left then HdK else TlK) (More a (Lit Nil))) w = (OK v,t) ⇒
 satC (if left then c else d) v
Proof
 strip_tac >> drule ok_prim >> strip_tac >> drule ok_more >> strip_tac >>
 imp_res_tac ok_litC >> res_tac >> fs [satC_def] >>
 Cases_on ‘left’ >> gvs [argsK_def,stepK_def,liftK_def,headD_def,tailD_def,ret_def]
QED
Theorem evidence_sound:
 ∀pf. validC ctx pf ⇒ ∀n w v t. contextC ctx l ∧ evalK p n l (codeC pf) w = (OK v,t) ⇒
 satC (resultC pf) v
Proof
 Induct >> simp [validC_def,codeC_def,resultC_def] >> rpt strip_tac
 >- (fs [contextC_def] >> res_tac >> Cases_on ‘n'’ >> gvs [evalK_def])
 >- metis_tac [ok_litC,satC_def]
 >- (drule ok_build >> strip_tac >> simp [satC_def] >> metis_tac [])
 >- simp [satC_def]
 >- (irule projectionC >> metis_tac [])
 >- simp [satC_def]
QED
Theorem checker_sound:
 checkC ctx e post pf ∧ contextC ctx l ∧ evalK p n l e w = (OK v,t) ⇒
 satC post v ∧ holds (keyC post) v
Proof
 rw [checkC_def] >> metis_tac [evidence_sound,matches_key]
QED
val _=export_theory();
