fun enterFetch pc raw len = prove(
 “!m ex regs st. enterCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [enterCode021_def,enterBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun enterReg fetch decoded =
 rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADD_def,
        dfn'AUIPC_def,dfn'JALR_def,in32BitMode_def,curArch_def,architecture_def,branchTo_def,write'GPR_def,quiet,changed,write_reg,
        timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >>
 rw [] >> gvs [] >> metis_tac [n2w_w2n];

val enter_move = prove(
 “!m ex regs st. enterCode021 m ex /\ bareStateL3021 m regs 0x1da68w st ==>
    bareStateL3021 m ((10 =+ regs 8) regs) 0x1da6aw (Next st) /\
    hostFrameL3021 st (Next st)”,
 enterReg (enterFetch “0x1da68w:word64” “Half 0x8522w” “2w:word64”) (EVAL “DecodeRVC 0x8522w”));

val enter_auipc = prove(
 “!m ex regs st. enterCode021 m ex /\ bareStateL3021 m regs 0x1da6aw st ==>
    bareStateL3021 m ((1 =+ 0x1da6aw) regs) 0x1da6ew (Next st) /\
    hostFrameL3021 st (Next st)”,
 enterReg (enterFetch “0x1da6aw:word64” “riscv$Word 0x97w” “4w:word64”) (EVAL “Decode 0x97w”));

val enter_jalr = prove(
 “!m ex regs st. enterCode021 m ex /\ bareStateL3021 m ((1 =+ 0x1da6aw) regs) 0x1da6ew st ==>
    bareStateL3021 m ((1 =+ 0x1da72w) regs) 0x1da80w (Next st) /\
    hostFrameL3021 st (Next st)”,
 enterReg (enterFetch “0x1da6ew:word64” “riscv$Word 0x016080e7w” “4w:word64”) (EVAL “Decode 0x016080e7w”));

val enter_steps = solve "enter_steps"
 (rpt gen_tac >> strip_tac >>
  drule_all enter_move >> strip_tac >>
  drule_all enter_auipc >> strip_tac >>
  drule_all enter_jalr >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“3”,“2”,“1”]) >>
  gvs [LET_THM,hostFrameL3021_def]);
