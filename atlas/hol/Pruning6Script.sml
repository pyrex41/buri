open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Vector6Theory;
val _=new_theory "Pruning6";
Definition fits6_def:
 fits6 pat v ⇔ (staticD pat ⇒ pat = quoteD v)
End
Definition values6_def:
 values6 ps x y ⇔ ∃vs. LIST_REL fits6 ps vs ∧ x = enc vs ∧ y = enc (prune ps vs)
End
Inductive plan6:
[~end6:] plan6 l [] (Lit Nil) (Lit Nil) []
[~keep:] ¬staticD pat ∧ plan6 l ps xs ys obs ⇒
 plan6 l (pat::ps) (More a xs) (More b ys) ((a,b)::obs)
[~omit:] pure5 l a v ∧ plan6 l ps xs ys obs ⇒
 plan6 l (quoteD v::ps) (More a xs) ys obs
End
Theorem vkeep:
 ¬staticD pat ∧ values6 ps x y ⇒ values6 (pat::ps) (Cell v x) (Cell v y)
Proof
 rw [values6_def] >> qexists_tac ‘v::vs’ >> simp [fits6_def,enc_def,prune_def]
QED
Theorem vomit:
 values6 ps x y ⇒ values6 (quoteD v::ps) (Cell v x) y
Proof
 rw [values6_def] >> qexists_tac ‘v::vs’ >> simp [fits6_def,enc_def,prune_def,staticD_def,quoteD_def]
QED
Theorem vconst:
 worlds C w t ∧ P v u ⇒ vec C P n (λk. (OK v,w)) (λk. (OK u,t))
Proof simp [vec_def,follows_def] >> strip_tac >> conj_tac >- (qexistsl_tac [‘(OK u,t)’,‘0’] >> simp [ans6_def]) >> qexistsl_tac [‘(OK v,w)’,‘0’] >> simp [ans6_def]
QED
Theorem identity6:
 nextK x (λv w. (OK v,w)) = x
Proof Cases_on ‘x’ >> Cases_on ‘q’ >> simp [nextK_def]
QED
Theorem prepend6:
 vec C (values6 ps) n X Y ⇒
 vec C (values6 (quoteD v::ps)) n (λk. nextK (X k) (λu h. (OK (Cell v u),h))) Y
Proof
 strip_tac >>
 mp_tac (Q.INST [‘X’ |-> ‘X’,‘Y’ |-> ‘Y’,‘P’ |-> ‘values6 ps’,
   ‘Q’ |-> ‘values6 (quoteD v::ps)’,‘f’ |-> ‘λk u h. (OK (Cell v u),h)’,
   ‘g’ |-> ‘λk u h. (OK u,h)’] vec_bind) >>
 simp [identity6,ETA_THM] >> disch_then irule >> rpt strip_tac >> irule vconst >> metis_tac [vomit]
QED
Theorem prune_run6:
 ∀ps xs ys obs. plan6 l ps xs ys obs ⇒
 ∀n. (∀a b m. MEM (a,b) obs ∧ m ≤ n ⇒ timed C p q m l a r b) ⇒
 ∀w t. worlds C w t ⇒
 vec C (values6 ps) n (λk. evalK p k l xs w) (λk. evalK q k r ys t)
Proof
 ho_match_mp_tac (Q.SPEC ‘l’ plan6_ind) >> rpt conj_tac >> rpt strip_tac >>
 Cases_on ‘n’ >> TRY (simp [vec_def,follows_def,evalK_def] >> NO_TAC)
 >- (irule vec_step >> simp [evalK_def] >> irule vconst >>
     simp [values6_def,prune_def,enc_def])
 >- (irule vec_step >> simp [evalK_def] >>
     ho_match_mp_tac (GEN_ALL vec_bind) >> qexists_tac ‘(=)’ >> simp [vec_eq] >>
     conj_tac >- (fs [timed_def] >> metis_tac [LESS_EQ_SUC_REFL]) >>
     rpt strip_tac >> ho_match_mp_tac (GEN_ALL vec_bind) >>
     qexists_tac ‘values6 ps’ >> conj_tac
     >- (first_x_assum irule >> simp [] >> rpt strip_tac >> fs [] >> metis_tac [LESS_EQ_SUC_REFL,LESS_EQ_TRANS]) >>
     rpt strip_tac >> irule vconst >> metis_tac [vkeep])
 >> ‘ready5 p l a v’ by metis_tac [pure_run] >> fs [ready5_def] >>
 irule vec_delay >>
 qexistsl_tac [‘λk. nextK (evalK p k l xs w) (λu h. (OK (Cell v u),h))’,‘m’,‘w’] >>
 rpt conj_tac >> TRY (ho_match_mp_tac (GEN_ALL prepend6) >> first_x_assum irule >> simp [] >> metis_tac [LESS_EQ_SUC_REFL,LESS_EQ_TRANS] >> NO_TAC) >>
 gen_tac >> simp [Once evalK_def,pad5_def] >> rw [nextK_def]
QED
val _=export_theory();


