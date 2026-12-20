fun runOpCalcFetch pc raw len = prove(
 “!m ex regs st. runOpCalcCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runOpCalcCode021_def,runOpCalcBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun runOpCalcStep pc bits short =
 let val (raw,len,decoded) =
       if short then (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
       else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = runOpCalcFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'SUB_def,
           dfn'ADD_def,dfn'JAL_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val calc_sub = prove(
 “!m ex regs st. runOpCalcCode021 m ex /\ bareStateL3021 m regs 0x1f730w st ==>
   bareStateL3021 m ((8 =+ (regs 12 - regs 9)) regs) 0x1f734w (Next st) /\
   hostFrameL3021 st (Next st)”,
 runOpCalcStep “0x1f730w:word64” “0x40960433w:word32” false);

val calc_add = prove(
 “!m ex regs st. runOpCalcCode021 m ex /\ bareStateL3021 m regs 0x1f15aw st ==>
   bareStateL3021 m ((8 =+ (regs 9 + regs 12)) regs) 0x1f15ew (Next st) /\
   hostFrameL3021 st (Next st)”,
 runOpCalcStep “0x1f15aw:word64” “0x00c48433w:word32” false);

fun calc_jump pc bits = prove(
 “!m ex regs st. runOpCalcCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
   bareStateL3021 m regs 0x1f746w (Next st) /\ hostFrameL3021 st (Next st)”,
 runOpCalcStep pc bits true);

val sub_jump = calc_jump “0x1f734w:word64” “0xa809w:word16”;
val add_jump = calc_jump “0x1f15ew:word64” “0xa3e5w:word16”;

fun calc_path step jump =
 rpt gen_tac >> PURE_REWRITE_TAC [COND_CLAUSES] >> strip_tac >>
 drule_all step >> strip_tac >>
 drule_all jump >> strip_tac >>
 rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“2”,“1”]) >>
 gvs [hostFrameL3021_def,LET_THM];

val _ = solve "run_op_calc"
 (Cases >> FIRST [calc_path calc_sub sub_jump, calc_path calc_add add_jump]);
