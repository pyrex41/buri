open HolKernel Parse boolLib bossLib listTheory alistTheory integerTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
open rich_listTheory Pure5Theory Checked5Theory AutoEscapeTheory BodyTheory;

val _=new_theory "Grow5";
val _ = computeLib.upd_compset intReduce.add_int_compset;
val inp=TextIO.openIn "grow5.data";
fun read4 () = case TextIO.inputLine inp of NONE => raise Fail "missing program"
 | SOME line => Parse.typedTerm [QUOTE line] “:functions”;
val gsrc_def=new_definition("gsrc_def",mk_eq(mk_var("gsrc",“:functions”),read4()));
val gdst_def=new_definition("gdst_def",mk_eq(mk_var("gdst",“:functions”),read4()));
val _=TextIO.closeIn inp;

Definition gnode_def:
 gnode l a r b ⇔
 (∃i u v x. ALOOKUP gsrc i = SOME ([u;v],a) ∧ ALOOKUP gdst i = SOME ([v],b) ∧
    l = [(u,Num 1);(v,x)] ∧ r = [(v,x)]) ∨
 (∃vs. ALOOKUP gsrc 1 = SOME ([3;2],a) ∧ ALOOKUP gdst 2 = SOME ([3;2],b) ∧
    LENGTH vs = 2 ∧ l = ZIP ([3;2],vs) ∧ r = l)
End
Theorem entry5:
 leaf l x = SOME (Num 1) ∧ cert5 gsrc gdst gnode l args r rest ⇒
 cert5 gsrc gdst gnode l (Named 1 (More x args)) r (Named 1 rest)
Proof
 ‘∃a b. ALOOKUP gsrc 1 = SOME ([3;2],a) ∧ ALOOKUP gdst 1 = SOME ([2],b)’
 by simp [gsrc_def,gdst_def,ALOOKUP_def] >>
 strip_tac >> irule cert5_drop >> simp [cert5_delay] >>
 rpt strip_tac >> Cases_on ‘vs’ >> gvs [gnode_def] >> metis_tac []
QED
Theorem back5:
 cert5 gsrc gdst gnode l args r rest ⇒
 cert5 gsrc gdst gnode l (Named 1 args) r (Named 2 rest)
Proof
 ‘∃a b. ALOOKUP gsrc 1 = SOME ([3;2],a) ∧ ALOOKUP gdst 2 = SOME ([3;2],b)’
 by simp [gsrc_def,gdst_def,ALOOKUP_def] >>
 strip_tac >> irule cert5_call >> simp [gnode_def] >> metis_tac []
QED
Theorem fold_two:
 ALOOKUP l 3 = SOME (Num 1) ⇒
 cert5 p q N l (Prim AddK (More (Var 3) (More (Lit (Num 1)) (Lit Nil)))) r (Lit (Num 2))
Proof
 strip_tac >> irule cert5_computed >> qexists_tac ‘Num 2’ >>
 conj_tac >> TRY (irule pure5_leaf >> simp [leaf_def] >> NO_TAC) >>
 irule pure5_prim >> qexists_tac ‘Cell (Num 1) (Cell (Num 1) Nil)’ >>
 simp [argsK_def,stepK_def,liftK_def,addD_def,checked_def,fits_def,ret_def] >>
 TRY (CONV_TAC intLib.REDUCE_CONV) >> simp [] >>
 REPEAT (irule pure5_pair >> conj_tac) >> irule pure5_leaf >> simp [leaf_def]
QED
Theorem growing_graph:
 closed5 gsrc gdst gnode
Proof
 rw [closed5_def,gnode_def] >>
 fs [gsrc_def,gdst_def,ALOOKUP_def] >>
 TRY (Cases_on ‘i=0’ >> Cases_on ‘i=1’ >> gvs [ALOOKUP_def]) >>
 TRY (Cases_on ‘vs’ >> gvs [] >> Cases_on ‘t’ >> gvs []) >>
 PURE_REWRITE_TAC [GSYM gsrc_def,GSYM gdst_def] >>
 REPEAT (FIRST [irule entry5,irule back5,irule fold_two,irule cert5_slot,irule cert5_read,
   irule cert5_lambda,irule cert5_branch,irule cert5_prim,irule cert5_pair,irule cert5_value,
   conj_tac,gen_tac]) >>
 simp [leaf_def,ALOOKUP_def,captures_def,used_def]
QED
Theorem growing_replay:
 ∃a b. ALOOKUP gsrc 0 = SOME ([0;1],a) ∧ ALOOKUP gdst 0 = SOME ([1],b) ∧
 ∀v ks out.
 (replay gsrc (λk. evalK gsrc k [(0,Num 1);(1,v)] a initial) ks out ⇔
  replay gdst (λk. evalK gdst k [(1,v)] b initial) ks out)
Proof
 ‘∃a b. ALOOKUP gsrc 0 = SOME ([0;1],a) ∧ ALOOKUP gdst 0 = SOME ([1],b)’ by
    simp [gsrc_def,gdst_def,ALOOKUP_def] >>
 qexistsl_tac [‘a’,‘b’] >> simp [] >> gen_tac >> irule clients5 >>
 qexists_tac ‘gnode’ >> simp [initial_related,growing_graph] >>
 metis_tac [growing_graph,closed5_def,gnode_def]
QED
val _=export_theory();



