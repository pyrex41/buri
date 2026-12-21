open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory Gap5Theory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
open RejectHTheory ForwardHTheory ScopeHTheory;
val _=new_theory "BlockH";
(* Extend the direct table reader by the view erasure used by n.emit. *)
Inductive wireH:
[~empty:] wireH keys T (Lit Nil) Nil
[~arg:] wireH keys F a x ∧ wireH keys T rest xs ⇒
 wireH keys T (More a rest) (Cell x xs)
[~literal:] wireH keys F (Lit v) (quoteD v)
[~var:] wireH keys F (Var i) (Sym i)
[~view:] wireH (SOME names) F a x ⇒ wireH (SOME names) F a (enc [Sym 38;pat;x])
[~perform:] wireH keys T args xs ⇒ wireH keys F (Prim PerformK args) (Cell (Sym 43) xs)
[~head:] wireH keys T args xs ⇒ wireH keys F (Prim HdK args) (Cell (Sym 19) xs)
[~cons:] wireH keys T args xs ⇒ wireH keys F (Prim ConsK args) (Cell (Sym 7) xs)
[~call:] wireH NONE T args xs ⇒ wireH NONE F (Named i args) (Cell (Sym 5) (Cell (Sym i) xs))
[~edge:] wireH (SOME names) T args xs ⇒
 wireH (SOME names) F (Named i args) (enc [Sym 39;names i;xs;Sym 32])
End
Inductive tableH:
[~empty:] tableH keys [] Nil
[~row:] wireH keys F a x ∧ tableH keys remainingRows rest ⇒
 tableH keys ((i,slotList,a)::remainingRows)
  (Cell (enc [(case keys of NONE => Sym i | SOME names => names i);enc (MAP Sym slotList);x]) rest)
End
Definition firstH_def:
 firstH a = Named 190 (More (Prim ConsK (More a (More (Var 36) (Lit Nil)))) (More (Var 36) (Lit Nil)))
End
Definition leftH_def:
 leftH s : functions = [(2,[113;36],firstH (Var 113));(190,[113;36],callG s);(186,[57;58],headH)]
End
Definition sendH_def:
 sendH = Named 186 (More (packet (Var 113)) (Lit Nil))
End
Definition rightH_def:
 rightH s : functions = [(186,[57],Lit s);(190,[113;36],sendH);(2,[36],firstH (Lit s))]
End
Definition namesH_def:
 namesH s (i:num) = if i=2 then rootKey s else if i=190 then rkH s else pkH s
End
Theorem linkedH:
 tableH NONE (leftH s) (inputH s) ∧ tableH (SOME (namesH s)) (rightH s) (outH s)
Proof
 simp [leftH_def,rightH_def,inputH_def,outH_def,relayH_def,firstH_def,callG_def,foldedG_def,
       sendH_def,packet_def,eff6_def,headH_def,pickBody_def] >>
 conj_tac >> NTAC 4 (simp [Once tableH_cases,enc_def,namesH_def]) >>
 REPEAT (CHANGED_TAC (simp [Once wireH_cases,enc_def,namesH_def,quoteD_def]))
QED
Definition generatedH_def:
 generatedH s = graphG (leftH s) (rightH s) (λi ps. i) (outH s) traceH
End
Theorem rowH:
 generatedH s [(113,Cell s x);(36,x)] (callG s) [(113,Cell s x);(36,x)] sendH
Proof
 simp [generatedH_def,graphG_def,outH_def,traceH_def,zipG_def,enc_def] >>
 qexistsl_tac [‘190’,‘[packetKey s;Sym 9]’,‘[113;36]’,‘[Cell s x;x]’] >>
 simp [leftH_def,rightH_def,rkH_def,enc_def,ALOOKUP_def,prune_def,ClosureGTheory.pairG,holds_any] >>
 simp [staticD_def,packetKey_def,shapeD_def,quoteD_def]
QED
Theorem blockedH:
 ∀s. specWF (inputH s) ∧ specOnline (inputH s) s (outH s) traceH ∧
 tableH NONE (leftH s) (inputH s) ∧ tableH (SOME (namesH s)) (rightH s) (outH s) ∧
 ¬closedPlus (leftH s) (rightH s) (generatedH s)
Proof
 gen_tac >> simp [wfH,onlineH,linkedH] >> strip_tac >>
 ‘certPlus (leftH s) (rightH s) (generatedH s) [(113,Cell s Nil);(36,Nil)]
     (callG s) [(113,Cell s Nil);(36,Nil)] sendH’ by metis_tac [rowH,closedPlus_def] >>
 fs [callG_def,sendH_def] >>
 metis_tac [gapH,
   prove(“ALOOKUP (leftH s) 186 = SOME ([57;58],headH)”,simp [leftH_def,ALOOKUP_def]),
   prove(“ALOOKUP (rightH s) 186 = SOME ([57],Lit s)”,simp [rightH_def,ALOOKUP_def])]
QED
val _=export_theory();
