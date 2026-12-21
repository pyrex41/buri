open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open AllocationDataTheory GenerateTheory Inter6Theory ShapeDriverTheory ShapeGapTheory Fundamental4Theory Checked6Theory;
val _=new_theory "ShapeWire";
(* Partial syntax relation for the witnessed fragment. No catch-all clause. *)
Inductive wireS:
[~empty:] wireS keys T (Lit Nil) Nil
[~arg:] wireS keys F a x ∧ wireS keys T rest xs ⇒
 wireS keys T (More a rest) (Cell x xs)
[~literal:] wireS keys F (Lit v) (quoteD v)
[~var:] wireS keys F (Var i) (Sym i)
[~perform:] wireS keys T args xs ⇒ wireS keys F (Prim PerformK args) (Cell (Sym 43) xs)
[~head:] wireS keys T args xs ⇒ wireS keys F (Prim HdK args) (Cell (Sym 19) xs)
[~cons:] wireS keys T args xs ⇒ wireS keys F (Prim ConsK args) (Cell (Sym 7) xs)
[~call:] wireS NONE T args xs ⇒ wireS NONE F (Named i args) (Cell (Sym 5) (Cell (Sym i) xs))
[~edge:] wireS (SOME names) T args xs ⇒
 wireS (SOME names) F (Named i args) (enc [Sym 39;names i;xs;Sym 32])
End
Inductive tableS:
[~empty:] tableS keys [] Nil
[~row:] wireS keys F a x ∧ tableS keys remainingRows rest ⇒
 tableS keys ((i,slotList,a)::remainingRows)
  (Cell (enc [(case keys of NONE => Sym i | SOME names => names i);enc (MAP Sym slotList);x]) rest)
End
Definition beforeS_def:
 beforeS = Named 186 (More (packet (Var 113)) (Lit Nil))
End
Definition afterS_def:
 afterS s = Named 186 (More (packet (Lit s)) (Lit Nil))
End
Definition fullS_def:
 fullS : functions = [(2,[113;36],beforeS);(186,[57],pickBody)]
End
Definition slimS_def:
 slimS s : functions = [(186,[57],Lit s);(2,[36],afterS s)]
End
Definition keysS_def:
 keysS s (i:num) = enc [Sym i;enc (if i = 2 then [quoteD s;Sym 9] else [shapeD (quoteD s) (Sym 9)])]
End
val (lhsS,rhsS)=dest_eq(concl shape_online);
val sourceS=hd(fst(listSyntax.dest_list(el 4 (snd(strip_comb lhsS)))));
fun split t = let val (_,xs)=strip_comb t in (hd xs,hd(tl xs)) end;
val (_,tailS)=split(rand rhsS);
val (rowsS,tailS')=split tailS;
val (evS,_)=split tailS';
Theorem tablesS:
 tableS NONE fullS ^sourceS ∧ tableS (SOME (keysS s)) (slimS s) ^rowsS
Proof
 simp [fullS_def,slimS_def,beforeS_def,afterS_def,eff6_def,packet_def,pickBody_def] >>
 conj_tac >> NTAC 3 (simp [Once tableS_cases,enc_def,keysS_def,quoteD_def,shapeD_def]) >>
 REPEAT (CHANGED_TAC (simp [Once wireS_cases,enc_def,keysS_def,quoteD_def,shapeD_def]))
QED
Theorem well_scoped:
 valid4 fullS ∧ valid4 (slimS s)
Proof
 simp [fullS_def,slimS_def,valid4_def,ALOOKUP_def] >>
 rw [] >> gvs [beforeS_def,afterS_def,packet_def,eff6_def,pickBody_def,used_def] >> metis_tac []
QED
Theorem refute6:
 ^lhsS = ret (enc [keysS s 2;^rowsS;^evS]) ∧
 tableS NONE fullS ^sourceS ∧ tableS (SOME (keysS s)) (slimS s) ^rowsS ∧
 valid4 fullS ∧ valid4 (slimS s) ∧
 (∀i j. keysS s i = keysS s j ⇔ i = j) ∧
 ¬∃N. closed6 fullS (slimS s) N ∧
      cert6 fullS (slimS s) N [(113,s);(36,x)] beforeS [(36,x)] (afterS s)
Proof
 simp [shape_online,tablesS,well_scoped] >>
 simp [enc_def,keysS_def,quoteD_def,shapeD_def] >> rpt strip_tac
 >- metis_tac [] >>
 mp_tac (Q.INST [‘p’|->‘fullS’,‘q’|->‘slimS s’,‘i’|->‘186’,‘j’|->‘186’,‘l’|->‘[(113,s);(36,x)]’,‘r’|->‘[(36,x)]’,‘a’|->‘Var 113’,‘b’|->‘Lit s’] no_graph) >>
 simp [beforeS_def,afterS_def,fullS_def,slimS_def,ALOOKUP_def] >> metis_tac []
QED
val _=export_theory();

