val timers_preserve = prove(
 “!s. NextFetch (checkTimers () s) = NextFetch s”,
 gen_tac >> simp [checkTimers_def,LET_THM] >>
 rpt (IF_CASES_TAC >> fs []) >>
 simp [NextFetch_def,write'MCSR_def]);

val scheduled_fetch = prove(
 “!s v. NextFetch (write'NextFetch v s) = v”,
 simp [NextFetch_def,write'NextFetch_def,combinTheory.UPDATE_def]);

val jal_next = solve "jal_next"
 (Cases >> rpt gen_tac >> strip_tac >>
  fs (entry_pc021_def :: jumpRewrite true @ jumpRewrite false) >>
  gvs (jumpRewrite true @ jumpRewrite false) >>
  simp [Next_def,LET_THM, EVAL “Decode 0x98d2806fw”, EVAL “Decode 0xa5c2806fw”,
        Run_def, dfn'JAL_def, write'GPR_def, branchTo_def, timers_preserve,
        scheduled_fetch] >>
  Cases_on `checkInterrupts () (checkTimers ()
    (write'NextFetch (SOME (BranchTo 0x661c2w)) fetched))` >>
  simp [jalRetireL3021_def,LET_THM] >>
  simp [tickClock_def, write'PC_def, PC_def, combinTheory.UPDATE_def, LET_THM]);

val _ = solve "bare_witness"
 (gen_tac >> strip_assume_tac (SPEC_ALL checked_block_witness) >>
  map_every qexists_tac [`m`,`ex`,
    `(ARB:riscv_state) with
       <| c_PC := K (entry_pc021 sub + 6w);
          c_MCSR := K ((MCSR ARB) with
             <| mtohost := 0w; mstatus := (MCSR ARB).mstatus with VM := 0w |>);
          MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>`] >>
  simp [bareBlockL3021_def,PC_def,MCSR_def] >> rw [] >> simp []);

val clean_fields = prove(
 “!s. PC (clear_logs () s) = PC s /\ MCSR (clear_logs () s) = MCSR s /\
      (clear_logs () s).MEM8 = s.MEM8”,
 simp [clear_logs_def,PC_def,MCSR_def]);

val keep_pc = prove(
 “!s d n. PC (write'Delta d s) = PC s /\ PC (write'Skip n s) = PC s”,
 simp [PC_def,write'Delta_def,write'Skip_def]);

val skip_mem = prove(“!s n. (write'Skip n s).MEM8 = s.MEM8”,simp [write'Skip_def]);

val bare_fetch = prove(
 “!sub m ex st. bareBlockL3021 sub m ex st ==>
   ?ins fetched. fetchBytes021 m ex (PC st) = SOME ins /\
       Fetch () (clear_logs () st) = (F_Result (riscv$Word ins),fetched) /\
       PC fetched = PC st”,
 Cases >> rpt gen_tac >> simp [bareBlockL3021_def,entry_pc021_def] >>
 strip_tac >>
 simp (jumpRewrite true @ jumpRewrite false) >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 qpat_x_assum `fullBlock021 _ _ _` (strip_assume_tac o
    SIMP_RULE (srw_ss()) [fullBlock021_def,jumpBytes021_def]) >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [skip_mem,boolify8_n2w,Fetch_def,clean_fields,translateAddr_def,vmType_def,rawReadInst_def,
       LET_THM,keep_pc]);

val _ = solve "bare_jal"
 (rpt gen_tac >> strip_tac >> imp_res_tac bare_fetch >>
  map_every qexists_tac [`ins`,`fetched`] >>
  fs [bareBlockL3021_def] >>
  mp_tac (Q.SPECL [`sub`,`m`,`ex`,`st`,`ins`,`fetched`] jal_next) >>
  simp [clean_fields]);
