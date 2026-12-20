fun reloadFetch g =
 (Cases >> rpt gen_tac >> strip_tac >>
  qexists_tac `SND (Fetch () (clear_logs () st))` >>
  imp_res_tac fetch_frame >>
  qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def,entry_pc021_def]) >>
  fs [reloadFirst021_def,reloadSecond021_def,entry_pc021_def] >>
  qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
  simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
        boolify8_n2w,clean_fields,delta_frame]) g;

val reload_fetch_x = prove(
 “!sub m ex regs st. reloadFirst021 sub m ex /\
    bareStateL3021 m regs (entry_pc021 sub + 62w) st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result (Half 0x6808w),s) /\
       bareStateL3021 m regs (entry_pc021 sub + 62w) s /\
       hostFrameL3021 st s /\ Skip s = 2w”, reloadFetch);

val reload_fetch_y = prove(
 “!sub m ex regs st. reloadSecond021 sub m ex /\
    bareStateL3021 m regs (entry_pc021 sub + 64w) st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result (riscv$Word 0x01843303w),s) /\
       bareStateL3021 m regs (entry_pc021 sub + 64w) s /\
       hostFrameL3021 st s /\ Skip s = 4w”, reloadFetch);

val reload_align = prove(
 “!a:word64. 7w && (a + 16w) = 7w && a /\ 7w && (a + 24w) = 7w && a”,
 blastLib.BBLAST_TAC);

fun reloadTac first =
 let val (fetch,a,v,imm,d,decoded) =
   if first then (reload_fetch_x,`regs 8 + 16w`,`regs 18`,`16w`,`10w`,EVAL “DecodeRVC 0x6808w”)
   else (reload_fetch_y,`regs 8 + 24w`,`y`,`24w`,`6w`,EVAL “Decode 0x1843303w”)
 in
  rpt gen_tac >> strip_tac >> imp_res_tac fetch >>
  fs [bareStateL3021_def,hostFrameL3021_def,reloadSlots021_def] >>
  mp_tac (Q.SPECL [`s`,`8w`,imm,d,a,v] ld_frame) >>
  mp_tac (Q.SPECL [`m`,a,v,`s`] alignedReadL3021) >>
  mp_tac (Q.SPEC a align_bits) >>
  simp [reload_align] >> rpt disch_tac >>
  simp ([Next_def, LET_THM, clean_fields,decoded,Run_def,write'GPR_def,
         quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
  gen_tac >> Cases_on `r = 0w` >> fs [] >>
  rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val reload_x = solve "reload_x" (reloadTac true);
val reload_y = solve "reload_y" (reloadTac false);

val reload_pair = solve "reload_pair"
 (rpt gen_tac >> strip_tac >>
  drule_all reload_x >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`m`,`ex`,`(10 =+ regs 18) regs`,`y`,`Next st`] reload_y) >>
  simp [] >>
  fs [reloadSlots021_def,hostFrameL3021_def,combinTheory.UPDATE_def]);
