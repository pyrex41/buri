val byte_read = prove(
 “!s a. ((7 >< 0) (rawReadData a s):word8) = s.MEM8 a”,
 rpt gen_tac >>
 `(w2w ((63 >< 3) a:61 word):word64) << 3 + w2w ((2 >< 0) a:word3) = a`
   by blastLib.BBLAST_TAC >>
 CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV (SYM (ASSUME “(w2w ((63 >< 3) (a:word64):61 word):word64) << 3 + w2w ((2 >< 0) a:word3) = a”))))) >>
 pop_assum kall_tac >>
 Cases_on `(2 >< 0) a :word3` >>
 `n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7` by (fs [dimword_def] >> decide_tac) >>
 simp [rawReadData_def,LET_THM,MEM_def] >> blastLib.BBLAST_TAC);
val lbu_frame = prove(
 “!s a. (MCSR s).mstatus.VM = 0w /\ GPR 10w s - 16w = a ==>
    dfn'LBU (10w,10w,4080w) s = write'GPR (w2w (s.MEM8 a),10w) s”,
 rpt strip_tac >> simp [dfn'LBU_def,translateAddr_def,vmType_def,LET_THM,byte_read] >> gvs []);
val qreg = prove(“!r:word5. (w2n r = 10 <=> r = 10w) /\ (w2n r = 11 <=> r = 11w)”,
 gen_tac >> rpt conj_tac >> eq_tac >> strip_tac >> gvs [] >> metis_tac [n2w_w2n]);
fun qstep pc bits short extra =
 let val (raw,len,decoded) =
       if short then (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
       else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = raiseQuietFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >> extra >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADDI_def,
           dfn'ADD_def,dfn'ANDI_def,dfn'SLLI_def,dfn'BEQ_def,dfn'BNE_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    TRY (gen_tac >> Cases_on `r = 0w` >> fs [qreg] >> rw [] >> gvs [qreg])
 end;
val qfirst = prove(
 “!m ex regs st. raiseQuietCode021 m ex /\ bareStateL3021 m regs 0x1c514w st /\ regs 10 <> 0w ==>
   bareStateL3021 m regs 0x1c516w (Next st) /\ hostFrameL3021 st (Next st)”,
 qstep “0x1c514w:word64” “0xc911w:word16” true ALL_TAC);
val qld = prove(
 “!m ex regs st v. raiseQuietCode021 m ex /\ bareStateL3021 m regs 0x1c516w st /\
    (regs 8 + 96w) && 7w = 0w /\ readLE021 8 m (regs 8 + 96w) = SOME v ==>
   bareStateL3021 m ((11 =+ v) regs) 0x1c518w (Next st) /\ hostFrameL3021 st (Next st)”,
 qstep “0x1c516w:word64” “0x702cw:word16” true
   (mp_tac (Q.SPECL [`s`,`8w`,`96w`,`11w`,`regs 8 + 96w`,`v`] ld_frame) >>
    mp_tac (Q.SPECL [`m`,`regs 8 + 96w`,`v`,`s`] alignedReadL3021) >>
    mp_tac (Q.SPEC `regs 8 + 96w` align_bits) >> simp [] >> rpt disch_tac));
val qshift = prove(
 “!m ex regs st. raiseQuietCode021 m ex /\ bareStateL3021 m regs 0x1c518w st ==>
   bareStateL3021 m ((10 =+ regs 10 << 4) regs) 0x1c51aw (Next st) /\ hostFrameL3021 st (Next st)”,
 qstep “0x1c518w:word64” “0x0512w:word16” true ALL_TAC);
val qadd = prove(
 “!m ex regs st. raiseQuietCode021 m ex /\ bareStateL3021 m regs 0x1c51aw st ==>
   bareStateL3021 m ((10 =+ (regs 10 + regs 11)) regs) 0x1c51cw (Next st) /\ hostFrameL3021 st (Next st)”,
 qstep “0x1c51aw:word64” “0x952ew:word16” true ALL_TAC);
val qlbu = prove(
 “!m ex regs st v. raiseQuietCode021 m ex /\ bareStateL3021 m regs 0x1c51cw st /\
    readLE021 1 m (regs 10 - 16w) = SOME v ==>
   bareStateL3021 m ((10 =+ v) regs) 0x1c520w (Next st) /\ hostFrameL3021 st (Next st)”,
 qstep “0x1c51cw:word64” “0xff054503w:word32” false
   (Cases_on `m (regs 10 - 16w)` >> gvs [EVAL “readLE021 1 m a”] >>
    qpat_assum `!a b. _` (fn th => imp_res_tac th) >>
    mp_tac (Q.SPECL [`s`,`regs 10 - 16w`] lbu_frame) >> simp [] >> strip_tac));
val qand = prove(
 “!m ex regs st. raiseQuietCode021 m ex /\ bareStateL3021 m regs 0x1c520w st ==>
   bareStateL3021 m ((11 =+ (regs 10 && 1w)) regs) 0x1c524w (Next st) /\ hostFrameL3021 st (Next st)”,
 qstep “0x1c520w:word64” “0x00157593w:word32” false ALL_TAC);
val qli = prove(
 “!m ex regs st. raiseQuietCode021 m ex /\ bareStateL3021 m regs 0x1c524w st ==>
   bareStateL3021 m ((10 =+ 2w) regs) 0x1c526w (Next st) /\ hostFrameL3021 st (Next st)”,
 qstep “0x1c524w:word64” “0x4509w:word16” true ALL_TAC);
val qlast = prove(
 “!m ex regs st. raiseQuietCode021 m ex /\ bareStateL3021 m regs 0x1c526w st ==>
   bareStateL3021 m regs (if regs 11 = 0w then 0x1c528w else 0x1c606w) (Next st) /\ hostFrameL3021 st (Next st)”,
 qstep “0x1c526w:word64” “0xe1e5w:word16” true (Cases_on `regs 11 = 0w`));
