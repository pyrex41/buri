open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
open rich_listTheory GuardedTheory AutoEscapeTheory BodyTheory;

val _=new_theory "Recur4";
val inp=TextIO.openIn "recur4.data";
fun read4 () = case TextIO.inputLine inp of NONE => raise Fail "missing program"
 | SOME line => Parse.typedTerm [QUOTE line] “:functions”;
val src4_def=new_definition("src4_def",mk_eq(mk_var("src4",“:functions”),read4()));
val dst4_def=new_definition("dst4_def",mk_eq(mk_var("dst4",“:functions”),read4()));
val _=TextIO.closeIn inp;
Definition node4_def:
 node4 l a r b ⇔ ∃i j v.
  ALOOKUP src4 i = SOME ([0;j],a) ∧ ALOOKUP dst4 i = SOME ([j],b) ∧
  l = [(0,Num 40);(j,v)] ∧ r = [(j,v)]
End
Theorem drop4:
 (∃j a b. ALOOKUP src4 i = SOME ([0;j],a) ∧ ALOOKUP dst4 i = SOME ([j],b)) ∧
 leaf l x = SOME (Num 40) ∧ cert4 src4 dst4 node4 l args r rest ⇒
 cert4 src4 dst4 node4 l (Named i (More x args)) r (Named i rest)
Proof
 strip_tac >> irule cert4_drop >> simp [cert4_delay] >>
 rpt strip_tac >> Cases_on ‘vs’ >> gvs [node4_def] >> metis_tac []
QED
Theorem tables4:
 ∀i a b j. ALOOKUP src4 i = SOME ([0;j],a) ∧ ALOOKUP dst4 i = SOME ([j],b) ⇒
 ∀v. cert4 src4 dst4 node4 [(0,Num 40);(j,v)] a [(j,v)] b
Proof
 simp [src4_def,dst4_def,ALOOKUP_def] >> rpt gen_tac >> REPEAT CASE_TAC >> simp [] >>
 rpt strip_tac >> gvs [] >>
 PURE_REWRITE_TAC [GSYM src4_def,GSYM dst4_def] >>
 REPEAT (FIRST [irule drop4,irule cert4_slot,irule cert4_read,irule cert4_lambda,
   irule cert4_branch,irule cert4_prim,irule cert4_pair,irule cert4_value,
   conj_tac,gen_tac]) >>
 simp [leaf_def,src4_def,dst4_def,ALOOKUP_def,captures_def,used_def]
QED
Theorem recur_closed:
 closed4 src4 dst4 node4
Proof rw [closed4_def,node4_def] >> metis_tac [tables4]
QED
Theorem recur_escape:
 ∀v a b. ALOOKUP src4 0 = SOME ([0;1],a) ∧ ALOOKUP dst4 0 = SOME ([1],b) ⇒
 ∀ks out.
 replay src4 (λk. evalK src4 k [(0,Num 40);(1,v)] a initial) ks out ⇔
 replay dst4 (λk. evalK dst4 k [(1,v)] b initial) ks out
Proof
 rpt gen_tac >> strip_tac >> irule clients4 >> qexists_tac ‘node4’ >>
 metis_tac [recur_closed,initial_related,tables4]
QED
Theorem actual_escape:
 ∃a b. ALOOKUP src4 0 = SOME ([0;1],a) ∧ ALOOKUP dst4 0 = SOME ([1],b) ∧
 ∀v ks out.
 (replay src4 (λk. evalK src4 k [(0,Num 40);(1,v)] a initial) ks out ⇔
  replay dst4 (λk. evalK dst4 k [(1,v)] b initial) ks out)
Proof
 ‘∃a b. ALOOKUP src4 0 = SOME ([0;1],a) ∧ ALOOKUP dst4 0 = SOME ([1],b)’ by
    simp [src4_def,dst4_def,ALOOKUP_def] >>
 metis_tac [recur_escape]
QED
val _=export_theory();
