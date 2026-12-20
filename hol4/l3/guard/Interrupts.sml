(* Timers update pending bits only. Enabled sources remain masked. *)
val timer_fields = prove(
 “!s. PC (checkTimers () s) = PC s /\
      NextFetch (checkTimers () s) = NextFetch s /\
      (!r. GPR r (checkTimers () s) = GPR r s) /\
      Skip (checkTimers () s) = Skip s /\
      (checkTimers () s).procID = s.procID /\
      (checkTimers () s).MEM8 = s.MEM8 /\
      (checkTimers () s).done = s.done /\
      (checkTimers () s).c_ExitCode = s.c_ExitCode /\
      (maskedL3021 (checkTimers () s) <=> maskedL3021 s) /\
      (MCSR (checkTimers () s)).mtohost = (MCSR s).mtohost /\
      (MCSR (checkTimers () s)).mstatus = (MCSR s).mstatus /\
      (MCSR (checkTimers () s)).mcpuid = (MCSR s).mcpuid”,
 gen_tac >> simp [checkTimers_def,LET_THM] >>
 rpt (IF_CASES_TAC >> fs []) >>
 simp [PC_def,NextFetch_def,GPR_def,gpr_def,Skip_def,maskedL3021_def,
       MCSR_def,write'MCSR_def,combinTheory.UPDATE_def]);

val quiet = prove(
 “!s. maskedL3021 s ==>
      checkInterrupts () (checkTimers () s) = (NONE,checkTimers () s)”,
 gen_tac >> strip_tac >>
 `maskedL3021 (checkTimers () s)` by simp [timer_fields] >>
 Cases_on `curPrivilege () (checkTimers () s)` >>
 fs [maskedL3021_def,checkInterrupts_def,checkPrivInterrupt_def,LET_THM]);
