fun pushFetch pc raw len = prove(
 “!m ex regs st. stackCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [stackCode021_def,stackBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);
val push_sp = prove(
 “!m ex regs st. stackCode021 m ex /\ bareStateL3021 m regs 0x1da40w st ==>
   bareStateL3021 m ((2 =+ (regs 2 - 16w)) regs) 0x1da42w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (pushFetch “0x1da40w:word64” “Half 0x1141w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def, LET_THM, clean_fields,EVAL “DecodeRVC 0x1141w”,Run_def,dfn'ADDI_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val push_align = prove(
 “!sp:word64. 7w && (sp + 8w) = 7w && sp /\ 7w && (sp - 16w) = 7w && sp”,
 blastLib.BBLAST_TAC);

fun pushStore pc ins d imm a v =
 let val fetch = pushFetch pc “Half ^ins” “2w:word64”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    mp_tac (Q.SPECL [`s`,`2w`,imm,d,a,v] sd_frame) >>
    simp [push_align] >> strip_tac >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^ins”,asSImm12_def,Run_def,
           quiet,changed,timer_fields,mem_fields] @ updates) >>
    match_mp_tac store_agree >> fs []
 end;

val push_link = prove(
 “!m ex regs st. stackCode021 m ex /\ regs 2 && 7w = 0w /\
   bareStateL3021 m regs 0x1da42w st ==>
   bareStateL3021 (storeLE021 SOME m (regs 2 + 8w) (regs 1)) regs 0x1da44w (Next st) /\
   (Next st).MEM8 = storeLE021 I st.MEM8 (regs 2 + 8w) (regs 1) /\
   (Next st).procID = st.procID /\ (Next st).done = st.done /\
   (Next st).c_ExitCode = st.c_ExitCode”,
 pushStore “0x1da42w:word64” “0xe406w:word16” `1w` `8w` `regs 2 + 8w` `regs 1`);

val push_saved = prove(
 “!m ex regs st. stackCode021 m ex /\ regs 2 && 7w = 0w /\
   bareStateL3021 m regs 0x1da44w st ==>
   bareStateL3021 (storeLE021 SOME m (regs 2) (regs 8)) regs 0x1da46w (Next st) /\
   (Next st).MEM8 = storeLE021 I st.MEM8 (regs 2) (regs 8) /\
   (Next st).procID = st.procID /\ (Next st).done = st.done /\
   (Next st).c_ExitCode = st.c_ExitCode”,
 pushStore “0x1da44w:word64” “0xe022w:word16” `8w` `0w` `regs 2` `regs 8`);
