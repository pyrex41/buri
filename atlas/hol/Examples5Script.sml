open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
open Pure5Theory Checked5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open GraphBoundaryTheory GuardedTheory Fundamental4Theory AllocationDataTheory;
val _=new_theory "Examples5";
Definition eqbody_def:
 eqbody = Prim EqK (More (Var 113) (More (Var 113) (Lit Nil)))
End
Definition eqrow_def:
 eqrow s (l:envK) a (r:envK) b ⇔ ∃x. l = [(113,s);(36,x)] ∧ a = eqbody ∧
    r = [(36,x)] ∧ b = Lit (Sym 1)
End
Theorem false_graph:
 valid4 [(2,[113;36],eqbody)] ∧ ¬closed4 p q (eqrow s)
Proof
 simp [valid4_def,ALOOKUP_def,eqbody_def] >> conj_tac
 >- (simp [used_def] >> metis_tac []) >>
 simp [closed4_def,eqrow_def,eqbody_def] >>
 metis_tac [impossible4]
QED
Theorem repaired:
 closed5 p q (eqrow s)
Proof
 rw [closed5_def,eqrow_def,eqbody_def] >> irule cert5_computed >> qexists_tac ‘Sym 1’ >>
 conj_tac >> TRY (irule pure5_leaf >> simp [leaf_def] >> NO_TAC) >>
 irule pure5_prim >> qexists_tac ‘Cell s (Cell s Nil)’ >>
 simp [argsK_def,stepK_def,liftK_def,equalD_def,ret_def,truth_def] >>
 REPEAT (irule pure5_pair >> conj_tac) >> irule pure5_leaf >> simp [leaf_def]
QED
Definition full5_def:
 full5 = Prim ConsK (More (Var 57) (More (Var 301) (Lit Nil)))
End
Definition slim5_def:
 slim5 s = Prim ConsK (More (Var 57) (More (Lit s) (Lit Nil)))
End
Definition orig5_def:
 orig5 = Named 300 (More (Var 36) (More (Var 113) (Lit Nil)))
End
Definition dest5_def:
 dest5 = Named 1 (More (Var 36) (Lit Nil))
End
Definition calls5_def:
 calls5 s (l:envK) a (r:envK) b ⇔
 (∃x. l = [(113,s);(36,x)] ∧ a = orig5 ∧ r = [(36,x)] ∧ b = dest5) ∨
 (∃x. l = [(57,x);(301,s)] ∧ a = full5 ∧ r = [(57,x)] ∧ b = slim5 s)
End
Definition src5_def:
 src5 : functions = [(2,[113;36],orig5);(300,[57;301],full5)]
End
Definition dst5_def:
 dst5 s : functions = [(1,[57],slim5 s);(2,[36],dest5)]
End
Theorem trailing:
 closed5 src5 (dst5 s) (calls5 s)
Proof
 rw [closed5_def,calls5_def,orig5_def,dest5_def,full5_def,slim5_def]
 >- (irule cert5_special >>
     qexistsl_tac [‘full5’,‘slim5 s’,‘Cell x Nil’,‘Cell x (Cell s Nil)’,‘[57;301]’,‘[57]’] >>
     simp [src5_def,dst5_def,ALOOKUP_def,argsK_def,calls5_def] >>
     rpt conj_tac >> REPEAT (irule pure5_pair >> conj_tac) >>
     irule pure5_leaf >> simp [leaf_def])
 >> REPEAT (FIRST [irule cert5_prim,irule cert5_pair,irule cert5_value,conj_tac]) >>
 simp [leaf_def]
QED
Theorem tail_replay:
 ∀ks out. replay src5 (λk. evalK src5 k [(113,s);(36,x)] orig5 initial) ks out ⇔
 replay (dst5 s) (λk. evalK (dst5 s) k [(36,x)] dest5 initial) ks out
Proof
 irule clients5 >> qexists_tac ‘calls5 s’ >> simp [initial_related,trailing] >>
 metis_tac [trailing,closed5_def,calls5_def]
QED



Theorem suffix_gap:
 ¬cert4 src5 (dst5 s) (calls5 s) [(113,s);(36,x)] orig5 [(36,x)] dest5
Proof
 simp [orig5_def,dest5_def] >>
 PURE_ONCE_REWRITE_TAC [cert4_cases] >>
 simp [src5_def,dst5_def,leaf_def,ALOOKUP_def,calls5_def,full5_def,orig5_def] >>
 disj2_tac >> Cases_on ‘s = Nil’ >- (qexists_tac ‘[Sym 1]’ >> simp []) >> qexists_tac ‘[Nil]’ >> simp []
QED

val budget5=funpow 26 numSyntax.mk_suc “n:num”;
val tailBudget5=funpow 46 numSyntax.mk_suc “n:num”;
Theorem driver_graph_separation:
 run onlineV3 ^budget5 [F;F;F;F;F] [sameSrc;s] unused = ret (sameOut s) ∧
 valid4 [(2,[113;36],eqbody)] ∧
 ¬closed4 [(2,[113;36],eqbody)] [(2,[36],Lit (Sym 1))] (eqrow s) ∧
 closed5 [(2,[113;36],eqbody)] [(2,[36],Lit (Sym 1))] (eqrow s)
Proof metis_tac [actual_fold,false_graph,repaired]
QED
Theorem trailing_graph_separation:
 run onlineV3 ^tailBudget5 [F;F;F;F;F] [tailSrc;s] unused = ret (tailOut s) ∧
 ¬closed4 src5 (dst5 s) (calls5 s) ∧ closed5 src5 (dst5 s) (calls5 s)
Proof
 simp [actual_tail,trailing,closed4_def] >>
 metis_tac [suffix_gap,calls5_def]
QED
val _=export_theory();
