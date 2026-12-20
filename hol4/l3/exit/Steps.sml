val slot_align = prove(
 “!a:word64. 7w && (a + 32w) = 7w && a”,blastLib.BBLAST_TAC);

fun exitLoad off ins dest imm addr =
 let val fetch = exitFetch off “riscv$Word ^ins” “4w:word64”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    mp_tac (Q.SPECL [`s`,`8w`,imm,dest,addr,`v`] ld_frame) >>
    mp_tac (Q.SPECL [`m`,addr,`v`,`s`] alignedReadL3021) >>
    mp_tac (Q.SPEC addr align_bits) >>
    simp [slot_align] >> rpt disch_tac >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “Decode ^ins”,Run_def,write'GPR_def,
           quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val load_result = prove(
 “!sub m ex regs st v. exitCode021 sub m ex /\ regs 8 && 7w = 0w /\
   readLE021 8 m (regs 8 + 32w) = SOME v /\ bareStateL3021 m regs (entry_pc021 sub + 256w) st ==>
   bareStateL3021 m ((18 =+ v) regs) (entry_pc021 sub + 260w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 exitLoad “256w:word64” “0x2043903w:word32” `18w` `32w` `regs 8 + 32w`);

val load_caller = prove(
 “!sub m ex regs st v. exitCode021 sub m ex /\ regs 8 && 7w = 0w /\
   readLE021 8 m (regs 8) = SOME v /\ bareStateL3021 m regs (entry_pc021 sub + 56w) st ==>
   bareStateL3021 m ((6 =+ v) regs) (entry_pc021 sub + 60w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 exitLoad “56w:word64” “0x43303w:word32” `6w` `0w` `regs 8`);

val return_aligned = prove(
 “!x:word64. ~word_bit 0 (0xFFFFFFFFFFFFFFFEw && x)”,blastLib.BBLAST_TAC);

fun exitHalf off ins =
 let val fetch = exitFetch off “Half ^ins” “2w:word64”
 in Cases >> rpt gen_tac >> strip_tac >> imp_res_tac fetch >>
    fs [bareStateL3021_def,hostFrameL3021_def,entry_pc021_def] >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^ins”,Run_def,
           dfn'JAL_def,dfn'ADD_def,dfn'JALR_def,branchTo_def,in32BitMode_def,
           curArch_def,architecture_def,return_aligned,write'GPR_def,
           quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;

val back = prove(
 “!sub m ex regs st. exitCode021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub + 260w) st ==>
   bareStateL3021 m regs (entry_pc021 sub + 54w) (Next st) /\ hostFrameL3021 st (Next st)”,
 exitHalf “260w:word64” “0xbf0dw:word16”);

val move_out = prove(
 “!sub m ex regs st. exitCode021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub + 54w) st ==>
   bareStateL3021 m ((10 =+ regs 18) regs) (entry_pc021 sub + 56w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 exitHalf “54w:word64” “0x854aw:word16”);

val jump_caller = prove(
 “!sub m ex regs st. exitCode021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub + 60w) st ==>
   bareStateL3021 m regs (regs 6 && ~~~1w) (Next st) /\ hostFrameL3021 st (Next st)”,
 exitHalf “60w:word64” “0x8302w:word16”);

val exit_steps = solve "exit_steps"
 (rpt gen_tac >> strip_tac >>
  drule_all load_result >> strip_tac >>
  drule_all back >> strip_tac >> drule_all move_out >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`m`,`ex`,`(10 =+ regs 10) ((18 =+ regs 10) regs)`,
                    `Next (Next (Next st))`,`ret`] load_caller) >>
  fs [combinTheory.UPDATE_def] >> strip_tac >>
  drule_all jump_caller >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“5”,“4”,“3”,“2”,“1”]) >>
  gvs [hostFrameL3021_def,LET_THM,exitRegs021_def,combinTheory.UPDATE_def]);
