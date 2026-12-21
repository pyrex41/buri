val _=new_theory "Atlas29";
val last29=Define ‘entry29 r = FST (splitJ (LAST (argsK r)))’;
val suffix29=prove(
 “∀todo ds out. visit next todo ds out ⇒ ∃front. out=front ++ ds”,
 ho_match_mp_tac visit_ind >> simp [] >> rpt strip_tac >>
 metis_tac [APPEND,APPEND_ASSOC,APPEND_NIL]);
val rootLast29=prove(
 “visit next [(k,[])] [] out ⇒ ∃front. out=front ++ [(k,[])]”,
 simp [Once visit_cases] >> strip_tac >> metis_tac [suffix29]);
val rows29=prove(
 “∀front. entry29 (recordsD f g (front ++ [(k,[])])) = k”,
 Induct >> simp [last29,recordsD_def,argsK_def,rowD_def,splitJ_def] >>
 gen_tac >> PairCases_on ‘h’ >> fs [last29,recordsD_def,argsK_def] >>
 Cases_on ‘front’ >> fs [recordsD_def,argsK_def] >>
 PairCases_on ‘h’ >> fs [recordsD_def,argsK_def]);
val residualEntry29=prove(
 “∀p s r d. specWF p ∧ specOnline p s r d ⇒ entry29 r=rootKey s”,
 rpt strip_tac >> mp_tac (Q.INST [‘s’|->‘s’] bundleF) >> simp [] >>
 strip_tac >> drule rootLast29 >> strip_tac >> gvs [rows29]);
val run29=Define ‘specRun prog args =
 if LENGTH args = 1 then
   let q=dstJ (targetO prog) prog in
    (q,λn. goK q (labelsJ prog (entry29 prog)) args n initial)
 else
   let p=srcJ sourceO prog in (p,λn. goK p 2 args n initial)’;
