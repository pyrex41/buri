open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open AllocationDataTheory GenerateTheory Inter6Theory InterDriverTheory Checked6Theory;
val _=new_theory "Wire6";
(* Partial syntax relation for the witnessed fragment. No catch-all clause. *)
Inductive wire6:
[~empty:] wire6 keys T (Lit Nil) Nil
[~arg:] wire6 keys F a x ∧ wire6 keys T rest xs ⇒
 wire6 keys T (More a rest) (Cell x xs)
[~literal:] wire6 keys F (Lit v) (quoteD v)
[~var:] wire6 keys F (Var i) (Sym i)
[~perform:] wire6 keys T args xs ⇒ wire6 keys F (Prim PerformK args) (Cell (Sym 43) xs)
[~cons:] wire6 keys T args xs ⇒ wire6 keys F (Prim ConsK args) (Cell (Sym 7) xs)
[~call:] wire6 NONE T args xs ⇒ wire6 NONE F (Named i args) (Cell (Sym 5) (Cell (Sym i) xs))
[~edge:] wire6 (SOME names) T args xs ⇒
 wire6 (SOME names) F (Named i args) (enc [Sym 39;names i;xs;Sym 32])
End
Inductive table6:
[~empty:] table6 keys [] Nil
[~row:] wire6 keys F a x ∧ table6 keys remainingRows rest ⇒
 table6 keys ((i,slotList,a)::remainingRows)
  (Cell (enc [(case keys of NONE => Sym i | SOME names => names i);enc (MAP Sym slotList);x]) rest)
End
Definition keys6_def:
 keys6 s (i:num) = enc [Sym i;enc (if i = 2 then [quoteD s;Sym 9] else [Sym 9;quoteD s;Sym 9])]
End
val (lhs6,rhs6)=dest_eq(concl inter_online);
val source6=hd(fst(listSyntax.dest_list(el 4 (snd(strip_comb lhs6)))));
fun split t = let val (_,xs)=strip_comb t in (hd xs,hd(tl xs)) end;
val (entry6,tail6)=split(rand rhs6);
val (rows6,tail6')=split tail6;
val (ev6,_)=split tail6';
Theorem tables6:
 table6 NONE full6 ^source6 ∧ table6 (SOME (keys6 s)) (slim6 s) ^rows6
Proof
 simp [full6_def,slim6_def,src6_def,dst6_def,eff6_def,mix6_def] >>
 conj_tac >> NTAC 3 (simp [Once table6_cases,enc_def,keys6_def,quoteD_def]) >> REPEAT (CHANGED_TAC (simp [Once wire6_cases,enc_def,keys6_def,quoteD_def]))
QED

Theorem mapped6:
 ^lhs6 = ret (enc [keys6 s 2;^rows6;^ev6]) ∧
 table6 NONE full6 ^source6 ∧ table6 (SOME (keys6 s)) (slim6 s) ^rows6 ∧
 (∀i j. keys6 s i = keys6 s j ⇔ i = j) ∧
 ¬cert5 full6 (slim6 s) N l src6 r dst6 ∧ closed6 full6 (slim6 s) (graph6 s)
Proof
 simp [inter_online,tables6,impossible5,inter_closed6] >>
 simp [enc_def,keys6_def,quoteD_def] >> metis_tac []
QED
val _=export_theory();
