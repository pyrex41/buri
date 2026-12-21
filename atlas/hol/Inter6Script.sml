open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory InterDriverTheory Pruning6Theory Checked6Theory;
val _=new_theory "Inter6";
Definition eff6_def:
 eff6 x = Prim PerformK (More x (Lit Nil))
End
Definition src6_def:
 src6 = Named 188 (More (eff6 (Var 36)) (More (Var 113)
         (More (eff6 (Lit (Sym 189))) (Lit Nil))))
End
Definition dst6_def:
 dst6 = Named 188 (More (eff6 (Var 36)) (More (eff6 (Lit (Sym 189))) (Lit Nil)))
End
Definition mix6_def:
 mix6 mid = Prim ConsK (More (Var 57)
   (More (Prim ConsK (More mid (More (Var 186) (Lit Nil)))) (Lit Nil)))
End
Definition full6_def:
 full6 : functions = [(2,[113;36],src6);(188,[57;187;186],mix6 (Var 187))]
End
Definition slim6_def:
 slim6 s : functions = [(188,[57;186],mix6 (Lit s));(2,[36],dst6)]
End
Definition graph6_def:
 graph6 s (l:envK) a (r:envK) b ⇔
 (∃x. l = [(113,s);(36,x)] ∧ a = src6 ∧ r = [(36,x)] ∧ b = dst6) ∨
 (∃x y. l = [(57,x);(187,s);(186,y)] ∧ a = mix6 (Var 187) ∧
         r = [(57,x);(186,y)] ∧ b = mix6 (Lit s))
End
Theorem scoped6:
 valid4 full6 ∧ valid4 (slim6 s)
Proof
 simp [full6_def,slim6_def,valid4_def,ALOOKUP_def] >>
 rw [] >> gvs [src6_def,dst6_def,eff6_def,mix6_def,used_def] >> metis_tac []
QED
Theorem impossible5:
 ¬cert5 full6 (slim6 s) N l src6 r dst6
Proof
 simp [src6_def,dst6_def,eff6_def] >> irule inter_gap >>
 simp [full6_def,slim6_def,ALOOKUP_def]
QED
Theorem inter_closed6:
 closed6 full6 (slim6 s) (graph6 s)
Proof
 rw [closed6_def,graph6_def]
 >- (simp [src6_def,dst6_def] >> irule cert6_pruned >>
     qexistsl_tac [‘mix6 (Var 187)’,‘mix6 (Lit s)’,
       ‘[(eff6 (Var 36),eff6 (Var 36));(eff6 (Lit (Sym 189)),eff6 (Lit (Sym 189)))]’,
       ‘[Sym 9;quoteD s;Sym 9]’,‘[57;187;186]’] >>
     simp [full6_def,slim6_def,ALOOKUP_def,prune_def,staticD_def,quoteD_def] >>
     rpt conj_tac
     >- (rw [eff6_def] >> irule cert6_prim >> irule cert6_pair >>
         conj_tac >> irule cert6_value >> simp [leaf_def])
     >- (rw [fits6_def,staticD_def,quoteD_def] >> gvs [graph6_def,prune_def,staticD_def,quoteD_def])
     >> PURE_REWRITE_TAC [GSYM quoteD_def] >> irule plan6_keep >> simp [] >> irule plan6_omit >> conj_tac >>
        TRY (irule pure5_leaf >> simp [leaf_def] >> NO_TAC) >>
        irule plan6_keep >> simp [plan6_end6])
 >> simp [mix6_def] >> REPEAT (FIRST [irule cert6_prim,irule cert6_pair,irule cert6_value,conj_tac]) >>
 simp [leaf_def]
QED
Theorem inter_replay:
 ∀ks out. replay full6 (λk. evalK full6 k [(113,s);(36,x)] src6 initial) ks out ⇔
 replay (slim6 s) (λk. evalK (slim6 s) k [(36,x)] dst6 initial) ks out
Proof
 irule clients6 >> qexists_tac ‘graph6 s’ >> simp [initial_related,inter_closed6] >>
 metis_tac [inter_closed6,closed6_def,graph6_def]
QED
val actual = concl inter_online;
Theorem separation6:
 ^actual ∧ valid4 full6 ∧ ¬closed5 full6 (slim6 s) (graph6 s) ∧
 closed6 full6 (slim6 s) (graph6 s)
Proof
 simp [inter_online,scoped6,inter_closed6,closed5_def] >>
 metis_tac [impossible5,graph6_def]
QED
val _=export_theory();



