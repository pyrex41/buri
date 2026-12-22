(* Read the low byte of a RV64 data access, as in raisequiet/Proof.sml.
   For the halfword read the alignment premise rules out a word crossing. *)
val unsigned_halfword_slliw = prove(
 “!x:word64. x <+ 65536w ==>
   (sw2sw (((31 >< 0) x:word32) << 4):word64) = x << 4”,
 gen_tac >> blastLib.BBLAST_TAC);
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
fun allocatorFetchRange projection pc raw len = prove(
 “!m ex r st. allocatorSizeFullCode021 m ex /\ bareStateL3021 m r ^pc st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
       bareStateL3021 m r ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _`
   (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 drule projection >> strip_tac >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,boolify16_n2w,boolify32_n2w,clean_fields,delta_frame]);
fun successStep projection pc bits short opDef extra =
 let val (raw,len,decoded) = if short then
      (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
    else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = allocatorFetchRange projection pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >> extra >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,opDef,translateAddr_def,vmType_def,byte_read,dfn'ADDI_def,
           dfn'ADD_def,dfn'SLLI_def,dfn'BNE_def,dfn'BEQ_def,dfn'BLTU_def,
           dfn'LUI_def,dfn'ADDIW_def,dfn'SRLI_def,dfn'SD_def,asSImm12_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,
           combinTheory.UPDATE_def,unsigned_halfword_slliw] @ updates) >>
    TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;
(* The success side of the unsigned size check starts at 0x4e232.
   A zero offset flag selects the short metadata format. *)
val realloc_mask = prove(
 “!m ex regs st. allocatorSizeFullCode021 m ex /\
   bareStateL3021 m regs 0x4e232w st ==>
   bareStateL3021 m ((12 =+ (regs 10 && 15w)) regs) 0x4e236w (Next st) /\
   hostFrameL3021 st (Next st)”,
 successStep (reallocRange 60 4) “0x4e232w:word64” “0x00f57613w:word32” false dfn'ANDI_def ALL_TAC);
val realloc_aligned = prove(
 “!m ex regs st. allocatorSizeFullCode021 m ex /\ regs 12 = 0w /\
   bareStateL3021 m regs 0x4e236w st ==>
   bareStateL3021 m regs 0x4e23cw (Next st) /\ hostFrameL3021 st (Next st)”,
 successStep (reallocRange 64 2) “0x4e236w:word64” “0xc219w:word16” true dfn'BEQ_def ALL_TAC);
val half_read = prove(
 “!s a. (a && 1w = 0w) ==>
    ((15 >< 0) (rawReadData a s):word16) = (s.MEM8 (a + 1w) @@ s.MEM8 a)”,
 rpt gen_tac >> strip_tac >>
 `(w2w ((63 >< 3) a:61 word):word64) << 3 + w2w ((2 >< 0) a:word3) = a`
   by blastLib.BBLAST_TAC >>
 `((2 >< 0) a:word3) = 0w \/ ((2 >< 0) a:word3) = 2w \/
   ((2 >< 0) a:word3) = 4w \/ ((2 >< 0) a:word3) = 6w` by (qpat_x_assum `a && 1w = 0w` mp_tac >> blastLib.BBLAST_TAC) >>
 qpat_x_assum `_ + _ = a` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [SYM th]))) >>
 simp [rawReadData_def,LET_THM,MEM_def,WORD_ADD_ASSOC] >> blastLib.BBLAST_TAC);
val unsigned_halfword_bound = prove(
 “!v:word16. (w2w v:word64) <+ 65536w”,
 gen_tac >> blastLib.BBLAST_TAC);
val lhu_offset = prove(
 “!s ptr. (MCSR s).mstatus.VM = 0w /\ GPR 10w s = ptr /\ ptr && 15w = 0w ==>
    dfn'LHU (12w,10w,4094w) s =
    write'GPR (w2w ((s.MEM8 (ptr - 1w) @@ s.MEM8 (ptr - 2w)):word16),12w) s”,
 rpt strip_tac >>
 `(ptr - 2w) && 1w = 0w` by (qpat_x_assum `ptr && 15w = 0w` mp_tac >> blastLib.BBLAST_TAC) >>
 mp_tac (Q.SPECL [`s`,`ptr - 2w`] half_read) >>
 simp [dfn'LHU_def,translateAddr_def,vmType_def,LET_THM,WORD_ADD_ASSOC] >>
 strip_tac >> simp [EVAL “-1w:word64”]);
val realloc_offset = prove(
 “!m ex regs st. allocatorSizeFullCode021 m ex /\
    bareStateL3021 m regs 0x4e23cw st /\ regs 10 && 15w = 0w ==>
    bareStateL3021 m ((12 =+ (w2w ((st.MEM8 (regs 10 - 1w) @@
      st.MEM8 (regs 10 - 2w)):word16):word64)) regs) 0x4e240w (Next st) /\
    hostFrameL3021 st (Next st)”,
 successStep (reallocRange 70 4) “0x4e23cw:word64” “0xffe55603w:word32”
   false lhu_offset
   (mp_tac (Q.SPECL [`s`,`regs 10`] lhu_offset) >> simp [] >> strip_tac));
val realloc_offset_flag = prove(
 “!m ex regs st. allocatorSizeFullCode021 m ex /\
    bareStateL3021 m regs 0x4e240w st ==>
    bareStateL3021 m ((13 =+ w2w (st.MEM8 (regs 10 - 4w))) regs) 0x4e244w (Next st) /\
    hostFrameL3021 st (Next st)”,
 successStep (reallocRange 74 4) “0x4e240w:word64” “0xffc54683w:word32”
   false dfn'LBU_def ALL_TAC);
val realloc_slot = prove(
 “!m ex regs st. allocatorSizeFullCode021 m ex /\
    bareStateL3021 m regs 0x4e244w st ==>
    bareStateL3021 m ((7 =+ w2w (st.MEM8 (regs 10 - 3w))) regs) 0x4e248w (Next st) /\
    hostFrameL3021 st (Next st)”,
 successStep (reallocRange 78 4) “0x4e244w:word64” “0xffd54383w:word32”
   false dfn'LBU_def ALL_TAC);
val realloc_short = prove(
 “!m ex regs st. allocatorSizeFullCode021 m ex /\ regs 13 = 0w /\
   bareStateL3021 m regs 0x4e248w st ==>
   bareStateL3021 m regs 0x4e260w (Next st) /\ hostFrameL3021 st (Next st)”,
 successStep (reallocRange 82 2) “0x4e248w:word64” “0xce81w:word16” true dfn'BEQ_def ALL_TAC);
val realloc_offset_shift = prove(
 “!m ex regs st. allocatorSizeFullCode021 m ex /\ regs 12 <+ 65536w /\
   bareStateL3021 m regs 0x4e260w st ==>
   bareStateL3021 m ((13 =+ (regs 12 << 4)) regs) 0x4e264w (Next st) /\
   hostFrameL3021 st (Next st)”,
 successStep (reallocRange 106 4) “0x4e260w:word64” “0x0046169bw:word32”
   false dfn'SLLIW_def ALL_TAC);
val realloc_subtract_header = prove(
 “!m ex regs st. allocatorSizeFullCode021 m ex /\
   bareStateL3021 m regs 0x4e264w st ==>
   bareStateL3021 m ((13 =+ (regs 10 - regs 13)) regs) 0x4e268w (Next st) /\
   hostFrameL3021 st (Next st)”,
 successStep (reallocRange 110 4) “0x4e264w:word64” “0x40d506b3w:word32”
   false dfn'SUB_def ALL_TAC);
local
 val pre = “allocatorSizeFullCode021 m ex /\ bareStateL3021 m regs 0x4e232w st /\
            regs 10 && 15w = 0w /\ st.MEM8 (regs 10 - 4w) = 0w”
 val [code,start,aligned,short] = CONJUNCTS (ASSUME pre)
 fun advance (th,(bare,frames,pcs)) =
   let val (m,r,s) = case snd (strip_comb (concl bare)) of
             [mem,regs,_,st] => (mem,regs,st)
           | _ => raise Fail "expected allocator bare state"
       val ex = rand (concl code)
       val step = SPECL [m,ex,r,s] th
       val rules = code::bare::aligned::short::frames
       val req = TAC_PROOF ((map concl rules,fst (dest_imp (concl step))),
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         fs [unsigned_halfword_bound,combinTheory.UPDATE_APPLY])
       val (b,h) = CONJ_PAIR (MP step (foldl (fn (h,t) => PROVE_HYP h t) req rules))
       val pc = CONJUNCT1 (PURE_REWRITE_RULE [bareStateL3021_def] b)
       val fields = CONJUNCTS (PURE_REWRITE_RULE [hostFrameL3021_def] h)
       val norm = SIMP_RULE (srw_ss()) (combinTheory.UPDATE_APPLY::frames)
   in (norm b,map norm fields,pc::pcs) end
 val (final,fields,pcs) = foldl advance (start,[],[])
      [realloc_mask,realloc_aligned,realloc_offset,realloc_offset_flag,realloc_slot,realloc_short]
 val result = GEN_ALL (DISCH pre (LIST_CONJ (rev pcs @ (final::fields))))
 val (final8,fields8,pcs8) = foldl advance (final,fields,pcs)
      [realloc_offset_shift,realloc_subtract_header]
 val result8 = GEN_ALL (DISCH pre (LIST_CONJ (rev pcs8 @ (final8::fields8))))
in
val realloc_short_header =
   if null (hyp result) andalso (Tag.isEmpty (Thm.tag result) orelse Tag.isDisk (Thm.tag result))
   then save_thm ("realloc_short_header",result)
   else raise Fail "unexpected short header assumptions";
val realloc_short_header_address =
   if null (hyp result8) andalso (Tag.isEmpty (Thm.tag result8) orelse Tag.isDisk (Thm.tag result8))
   then save_thm ("realloc_short_header_address",result8)
   else raise Fail "unexpected short header address assumptions"
end;
