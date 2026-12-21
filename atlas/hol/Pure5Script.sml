open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory BackEdge4Theory;
val _=new_theory "Pure5";
Inductive pure5:
[~leaf:] leaf l a = SOME v ⇒ pure5 l a v
[~pair:] pure5 l a v ∧ pure5 l b u ⇒ pure5 l (More a b) (Cell v u)
[~prim:] pure5 l a v ∧ (∀w. stepK opn (argsK v) w = (OK u,w)) ⇒ pure5 l (Prim opn a) u
[~yes:] pure5 l g (Sym 1) ∧ pure5 l a v ⇒ pure5 l (IfK g a b) v
[~no:] pure5 l g (Sym 0) ∧ pure5 l b v ⇒ pure5 l (IfK g a b) v
End
Definition ready5_def:
 ready5 p l a v ⇔ ∃m. ∀k w. evalK p k l a w =
   if m ≤ k then (OK v,w) else (Timeout,w)
End
Theorem pure_run:
 ∀l a v. pure5 l a v ⇒ ready5 p l a v
Proof
 gen_tac >> ho_match_mp_tac (Q.SPEC ‘l’ pure5_ind) >> simp [ready5_def] >> rpt strip_tac
 >- (qexists_tac ‘1’ >> Cases >> simp [CONJUNCT1 evalK_def] >> metis_tac [leaf_eval])
 >- (qexists_tac ‘SUC (MAX m m')’ >> Cases >> simp [evalK_def,MAX_LE] >>
     rw [nextK_def] >> gvs [nextK_def])
 >- (qexists_tac ‘SUC m’ >> Cases >> simp [evalK_def] >> rw [nextK_def])
 >> qexists_tac ‘SUC (MAX m m')’ >> Cases >> simp [evalK_def,MAX_LE] >>
    rw [nextK_def] >> gvs [nextK_def]
QED
Theorem pure_timed:
 pure5 l a v ∧ pure5 r b v ⇒ timed C p q n l a r b
Proof
 strip_tac >>
 ‘ready5 p l a v ∧ ready5 q r b v’ by metis_tac [pure_run] >>
 fs [ready5_def,timed_def,tracks_def,follows_def] >> rw [] >>
 gvs [] >> TRY (qexistsl_tac [‘(OK v,t)’,‘m'’] >> simp [agrees_def] >> NO_TAC) >> qexistsl_tac [‘(OK v,w)’,‘m’] >> simp [agrees_def]
QED
Definition pad5_def:
 pad5 m w (f:num -> resultK) k = if m ≤ k then f k else (Timeout,w)
End
Theorem pad_follows:
 follows R (X n) Y ⇒ follows R (pad5 a w X n) (pad5 b t Y)
Proof
 rw [follows_def,pad5_def] >> res_tac >> qexistsl_tac [‘y’,‘MAX b m’] >> simp [MAX_LE]
QED
Theorem pad_tracks:
 tracks C n X Y ⇒ tracks C n (pad5 a w X) (pad5 b t Y)
Proof simp [tracks_def] >> metis_tac [pad_follows]
QED
Theorem call_pad:
 ALOOKUP p i = SOME (xs,a) ∧ pure5 l e v ∧ LENGTH xs = LENGTH (argsK v) ⇒
 ∃m. ∀w. (λk. evalK p (SUC k) l (Named i e) w) =
   pad5 m w (λk. evalK p k (ZIP (xs,argsK v)) a w)
Proof
 strip_tac >> ‘ready5 p l e v’ by metis_tac [pure_run] >> fs [ready5_def] >>
 qexists_tac ‘m’ >> simp [FUN_EQ_THM,pad5_def,Once evalK_def] >> rw [nextK_def]
QED
Theorem specialized_call:
 ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 pure5 l e v ∧ pure5 r f u ∧ LENGTH xs = LENGTH (argsK v) ∧ LENGTH ys = LENGTH (argsK u) ∧
 timed C p q n (ZIP (xs,argsK v)) a (ZIP (ys,argsK u)) b ⇒
 timed C p q (SUC n) l (Named i e) r (Named j f)
Proof
 rw [timed_def] >> irule tracks_step >>
 drule_all (GEN_ALL call_pad) >> strip_tac >>
 ‘∃z. ∀h. (λk. evalK q (SUC k) r (Named j f) h) =
   pad5 z h (λk. evalK q k (ZIP (ys,argsK u)) b h)’ by metis_tac [call_pad] >>
 ‘∃z. ∀h. (λk. evalK p (SUC k) l (Named i e) h) =
   pad5 z h (λk. evalK p k (ZIP (xs,argsK v)) a h)’ by metis_tac [call_pad] >>
 simp [] >> irule pad_tracks >> metis_tac [timed_def]
QED


Theorem pure_select:
 pure5 l g (if test then Sym 1 else Sym 0) ∧
 timed C p q n l (if test then a else b) r d ∧
 timed C p q (SUC n) l (if test then a else b) r d ⇒
 timed C p q (SUC n) l (IfK g a b) r d
Proof
 strip_tac >>
 ‘ready5 p l g (if test then Sym 1 else Sym 0)’ by metis_tac [pure_run] >>
 fs [ready5_def] >> simp [timed_def] >> rpt strip_tac >>
 irule tracks_trim >>
 qexistsl_tac [‘λk. evalK p k l (View (if test then a else b)) w’,‘SUC m’] >>
 BETA_TAC >> rpt conj_tac
 >- (Cases >> simp [evalK_def] >> rw [nextK_def] >> gvs [nextK_def])
 >- (simp [evalK_def] >> rw [nextK_def] >> gvs [nextK_def])
 >> drule_all (GEN_ALL delay_view) >> simp [timed_def] >> metis_tac []
QED
val _=export_theory();
