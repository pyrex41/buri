val reserve = prove(
 “(!s d. (write'Delta d s).c_ReserveLoad = s.c_ReserveLoad) /\
  (!s n. (write'Skip n s).c_ReserveLoad = s.c_ReserveLoad) /\
  (!s. (clear_logs () s).c_ReserveLoad = s.c_ReserveLoad) /\
  (!s n. (write'PC n s).c_ReserveLoad = s.c_ReserveLoad) /\
  (!s. (tickClock () s).c_ReserveLoad = s.c_ReserveLoad) /\
  (!s. (incrInstret () s).c_ReserveLoad = s.c_ReserveLoad) /\
  (!s. (checkTimers () s).c_ReserveLoad = s.c_ReserveLoad)”,
 simp [write'Delta_def,write'Skip_def,clear_logs_def,write'PC_def,
       tickClock_def,incrInstret_def,checkTimers_def,LET_THM] >>
 rpt (gen_tac ORELSE IF_CASES_TAC) >> simp [write'MCSR_def]);

fun storeArgs name =
 let val tm = #2 (valOf (List.find (fn (id,_) => id = name) goals))
 in #2 (strip_comb (#2 (dest_forall tm))) end;

fun storeFetch name raw len =
 let val args = storeArgs name
     val off = List.nth(args,1)
     val bytes = List.nth(args,2)
 in prove(
  “!sub m ex regs st.
   EVERY (λ(i,b). m (entry_pc021 sub + i) = SOME b /\ ex (entry_pc021 sub + i)) ^bytes /\
   bareStateL3021 m regs (entry_pc021 sub + ^off) st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
       bareStateL3021 m regs (entry_pc021 sub + ^off) s /\
       hostFrameL3021 st s /\ Skip s = ^len /\ s.c_ReserveLoad = st.c_ReserveLoad”,
 (Cases >> rpt gen_tac >> strip_tac >>
  qexists_tac `SND (Fetch () (clear_logs () st))` >>
  imp_res_tac fetch_frame >>
  qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def,entry_pc021_def]) >>
  fs [entry_pc021_def] >>
  qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
  simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
        boolify8_n2w,clean_fields,delta_frame,reserve])) end;
