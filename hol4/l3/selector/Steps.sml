fun selectorFetch pc raw len = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [selectorCode021_def,selectorBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun selectorStep pc bits short =
 let val (raw,len,decoded) =
       if short then (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
       else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = selectorFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADDI_def,
           dfn'ADD_def,dfn'AUIPC_def,dfn'SLLI_def,dfn'JAL_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val selector_limit = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da46w st ==>
   bareStateL3021 m ((12 =+ 148w) regs) 0x1da4aw (Next st) /\ hostFrameL3021 st (Next st)”,
 selectorStep “0x1da46w:word64” “0x09400613w:word32” false);

val selector_vm = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da4aw st ==>
   bareStateL3021 m ((8 =+ regs 10) regs) 0x1da4cw (Next st) /\ hostFrameL3021 st (Next st)”,
 selectorStep “0x1da4aw:word64” “0x842aw:word16” true);

val selector_branch = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da4cw st ==>
   bareStateL3021 m regs (if regs 12 <+ regs 11 then 0x1da62w else 0x1da50w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (selectorFetch “0x1da4cw:word64” “riscv$Word 0x00b66b63w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 12 <+ regs 11` >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x00b66b63w”,Run_def,
        dfn'BLTU_def,in32BitMode_def,curArch_def,architecture_def,
        branchTo_def,quiet,changed,timer_fields] @ updates));

val selector_zero = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da62w st ==>
   bareStateL3021 m ((10 =+ 0w) regs) 0x1da64w (Next st) /\ hostFrameL3021 st (Next st)”,
 selectorStep “0x1da62w:word64” “0x4501w:word16” true);

val selector_shift = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da50w st ==>
   bareStateL3021 m ((10 =+ (regs 11 << 4)) regs) 0x1da54w (Next st) /\ hostFrameL3021 st (Next st)”,
 selectorStep “0x1da50w:word64” “0x00459513w:word32” false);

val selector_auipc = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da54w st ==>
   bareStateL3021 m ((12 =+ 0x60a54w) regs) 0x1da58w (Next st) /\ hostFrameL3021 st (Next st)”,
 selectorStep “0x1da54w:word64” “0x00043617w:word32” false);

val selector_addi = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da58w st ==>
   bareStateL3021 m ((12 =+ (regs 12 + 0xfffffffffffffb34w)) regs) 0x1da5cw (Next st) /\ hostFrameL3021 st (Next st)”,
 selectorStep “0x1da58w:word64” “0xb3460613w:word32” false);

val selector_add = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da5cw st ==>
   bareStateL3021 m ((10 =+ (regs 10 + regs 12)) regs) 0x1da5ew (Next st) /\ hostFrameL3021 st (Next st)”,
 selectorStep “0x1da5cw:word64” “0x9532w:word16” true);

val selector_jump = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da60w st ==>
   bareStateL3021 m regs 0x1da64w (Next st) /\ hostFrameL3021 st (Next st)”,
 selectorStep “0x1da60w:word64” “0xa011w:word16” true);
