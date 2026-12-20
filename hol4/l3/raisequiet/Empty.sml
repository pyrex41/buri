fun raiseQuietStep pc raw decode instr len =
 let val fetch = raiseQuietFetch pc “Half ^raw” “^len”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^decode”,Run_def,
           instr,in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;

val raise_quiet_empty_step = prove(
 “!m ex regs st. raiseQuietCode021 m ex /\ regs 10 = 0w /\
   bareStateL3021 m regs 0x1c514w st ==>
   bareStateL3021 m regs 0x1c528w (Next st) /\ hostFrameL3021 st (Next st) /\
   (!p. (Next st).MEM8 p = st.MEM8 p)”,
 raiseQuietStep “0x1c514w:word64” “0xc911w:word16” “0xc911w:word16”
   dfn'BEQ_def “2w:word64”);
val raise_quiet_empty = prove(
 #2 (valOf (List.find (fn (n,_) => n = "raise_quiet_empty") goals)),
 rpt gen_tac >> strip_tac >>
 drule_all raise_quiet_empty_step >>
 simp [FUNPOW,LET_THM]);

val raise_quiet_state = prove(“!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with
       <| done := F; c_PC := K pc;
          c_NextFetch := K NONE;
          c_gpr := K (λr. regs (w2n r));
          c_MCSR := K ((MCSR ARB) with
             <| mtohost := 0w;
                mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
                mstatus := (MCSR ARB).mstatus with VM := 0w;
                mie := (MCSR ARB).mie with
                   <| STIE := F; SSIE := F; HTIE := F;
                      HSIE := F; MTIE := F; MSIE := F |> |>);
          MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
  simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);
val raise_quiet_empty_witness = prove(
 #2 (valOf (List.find (fn (n,_) => n = "raise_quiet_empty_witness") goals)),
 rpt gen_tac >>
 qexists_tac `λr. if r = 10 then 0w else if r = 8 then vm else 0w` >>
 qexists_tac `ALOOKUP raiseQuietBytes021` >>
 qexists_tac `K T` >>
 strip_assume_tac (Q.SPECL [`ALOOKUP raiseQuietBytes021`,
   `λr. if r = 10 then 0w else if r = 8 then vm else 0w`, `0x1c514w`] raise_quiet_state) >>
 qexists_tac `st` >>
 simp [raiseQuietCode021_def,raiseQuietBytes021_def,
       bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,NextFetch_def,
       GPR_def,gpr_def] >> EVAL_TAC);
val _ = solve "raise_quiet_empty" (ACCEPT_TAC raise_quiet_empty);
val _ = solve "raise_quiet_empty_witness" (ACCEPT_TAC raise_quiet_empty_witness);
