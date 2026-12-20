fun runTransferFetch pc raw len = prove(
 “!m ex regs st. runTransferCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runTransferCode021_def,runTransferBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun runTransferStep pc bits =
 let val decoded = EVAL “DecodeRVC ^bits”
     val fetch = runTransferFetch pc “Half ^bits” “2w:word64”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADDI_def,
           dfn'ADD_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val vm_align = prove(
 “!vm:word64. 7w && (vm + 56w) = 7w && vm /\ 7w && (vm + 64w) = 7w && vm”,
 blastLib.BBLAST_TAC);

fun runArgLoad first =
 let val (pc,ins,len,d,imm,a,decoded) =
       if first then (“0x1daacw:word64”,“Half 0x7d10w”,“2w:word64”,
                      `12w`,`56w`,`regs 10 + 56w`,EVAL “DecodeRVC 0x7d10w”)
       else (“0x1daaew:word64”,“riscv$Word 0x04053a83w”,“4w:word64”,
             `21w`,`64w`,`regs 10 + 64w`,EVAL “Decode 0x04053a83w”)
     val fetch = runTransferFetch pc ins len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    mp_tac (Q.SPECL [`s`,`10w`,imm,d,a,`v`] ld_frame) >>
    mp_tac (Q.SPECL [`m`,a,`v`,`s`] alignedReadL3021) >>
    mp_tac (Q.SPEC a align_bits) >>
    simp [vm_align] >> rpt disch_tac >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,write'GPR_def,
           quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >>
    rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val load_first = prove(
 “!m ex regs st v. runTransferCode021 m ex /\ regs 10 && 7w = 0w /\
   readLE021 8 m (regs 10 + 56w) = SOME v /\ bareStateL3021 m regs 0x1daacw st ==>
   bareStateL3021 m ((12 =+ v) regs) 0x1daaew (Next st) /\ hostFrameL3021 st (Next st)”,
 runArgLoad true);

val load_second = prove(
 “!m ex regs st v. runTransferCode021 m ex /\ regs 10 && 7w = 0w /\
   readLE021 8 m (regs 10 + 64w) = SOME v /\ bareStateL3021 m regs 0x1daaew st ==>
   bareStateL3021 m ((21 =+ v) regs) 0x1dab2w (Next st) /\ hostFrameL3021 st (Next st)”,
 runArgLoad false);

val add_disp = prove(
 “!m ex regs st. runTransferCode021 m ex /\ bareStateL3021 m regs 0x1dab2w st ==>
   bareStateL3021 m ((13 =+ (regs 13 + regs 14)) regs) 0x1dab4w (Next st) /\ hostFrameL3021 st (Next st)”,
 runTransferStep “0x1dab2w:word64” “0x96baw:word16”);

val load_ten = prove(
 “!m ex regs st. runTransferCode021 m ex /\ bareStateL3021 m regs 0x1dab4w st ==>
   bareStateL3021 m ((20 =+ 10w) regs) 0x1dab6w (Next st) /\ hostFrameL3021 st (Next st)”,
 runTransferStep “0x1dab4w:word64” “0x4a29w:word16”);

val return_aligned = prove(
 “!x:word64. ~word_bit 0 (0xFFFFFFFFFFFFFFFEw && x)”,blastLib.BBLAST_TAC);

val jr_disp = prove(
 “!m ex regs st. runTransferCode021 m ex /\ bareStateL3021 m regs 0x1dab6w st ==>
   bareStateL3021 m regs (regs 13 && ~~~1w) (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (runTransferFetch “0x1dab6w:word64” “Half 0x8682w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x8682w”,Run_def,dfn'JALR_def,
        branchTo_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,return_aligned,timer_fields] @ updates));
