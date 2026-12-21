open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory
 MachineTheory HeapTheory LinkTheory RawTheory DirectCertTheory EscapeTestsTheory WorldBijectionTheory;
val _=new_theory "OriginWorld";
Definition sourceW_def:
 sourceW = SND (entryK (beforeD twoD) 2 [Sym 0;Nil] 2 initial)
End
Definition targetW_def:
 targetW = SND (entryK (decodeK (targetTwo 0)) 0 [Nil] 1 initial)
End
Definition survivingLink_def:
 survivingLink = join (λi j. F) 2 0
End
Theorem survivor_world:
 paired (λR x y. x = y) survivingLink sourceW targetW
Proof
 simp [paired_def,survivingLink_def,bij_def,join_def] >> EVAL_TAC >> simp []
QED
Theorem survivor_values:
 FST (entryK (beforeD twoD) 2 [Sym 0;Nil] 2 initial) = OK (Proc 2) ∧
 FST (entryK (decodeK (targetTwo 0)) 0 [Nil] 1 initial) = OK (Proc 0) ∧
 related survivingLink (Proc 2) (Proc 0)
Proof simp [survivingLink_def,renumber] >> EVAL_TAC
QED
Theorem survivor_enter:
 evalK p (SUC (SUC n)) l (Enter (Proc 2) (Cell x Nil)) sourceW = (OK x,sourceW) ∧
 evalK q (SUC (SUC m)) r (Enter (Proc 0) (Cell y Nil)) targetW = (OK y,targetW)
Proof
 ‘ALOOKUP sourceW.heap 2 = SOME (SOME 60,Var 60,[]) ∧
  ALOOKUP targetW.heap 0 = SOME (SOME 60,Var 60,[])’ by EVAL_TAC >>
 simp [apply_capture,evalK_def,ALOOKUP_def]
QED
val _=export_theory();

