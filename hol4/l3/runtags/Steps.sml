fun runTagsFetch pc raw len = prove(
 “!m ex regs st. runTagsCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runTagsCode021_def,runTagsBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun tagMask pc bits =
 let val fetch = runTagsFetch pc “riscv$Word ^bits” “4w:word64”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “Decode ^bits”,Run_def,dfn'ANDI_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val mask_first = prove(
 “!m ex regs st. runTagsCode021 m ex /\ bareStateL3021 m regs 0x1dc34w st ==>
   bareStateL3021 m ((13 =+ (regs 12 && 3w)) regs) 0x1dc38w (Next st) /\ hostFrameL3021 st (Next st)”,
 tagMask “0x1dc34w:word64” “0x00367693w:word32”);

val mask_second = prove(
 “!m ex regs st. runTagsCode021 m ex /\ bareStateL3021 m regs 0x1dc56w st ==>
   bareStateL3021 m ((14 =+ (regs 21 && 3w)) regs) 0x1dc5aw (Next st) /\ hostFrameL3021 st (Next st)”,
 tagMask “0x1dc56w:word64” “0x003af713w:word32”);

fun tagBranch first =
 let val (fetch,test,decoded) =
       if first then (runTagsFetch “0x1dc38w:word64” “Half 0xce99w” “2w:word64”,
                      `regs 13 = 0w`,EVAL “DecodeRVC 0xce99w”)
       else (runTagsFetch “0x1dc5aw:word64” “riscv$Word 0x6e070ee3w” “4w:word64”,
             `regs 14 = 0w`,EVAL “Decode 0x6e070ee3w”)
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    Cases_on test >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,
           dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,
           branchTo_def,quiet,changed,timer_fields] @ updates)
 end;

val branch_first = prove(
 “!m ex regs st. runTagsCode021 m ex /\ bareStateL3021 m regs 0x1dc38w st ==>
   bareStateL3021 m regs (if regs 13 = 0w then 0x1dc56w else 0x1dc3aw) (Next st) /\
   hostFrameL3021 st (Next st)”,tagBranch true);

val branch_second = prove(
 “!m ex regs st. runTagsCode021 m ex /\ bareStateL3021 m regs 0x1dc5aw st ==>
   bareStateL3021 m regs (if regs 14 = 0w then 0x1eb56w else 0x1dc5ew) (Next st) /\
   hostFrameL3021 st (Next st)”,tagBranch false);
