fun fatal_load fetch decode a =
 rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`m`,a,`v`,`s`] fatal_read) >>
 simp [] >> strip_tac >>
 simp ([Next_def,LET_THM,clean_fields,decode,Run_def,dfn'LD_def,
        in32BitMode_def,curArch_def,architecture_def,translateAddr_def,vmType_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n];

val get_ptr = prove(
 “!m ex regs st v. vmRootFatalCode021 m ex /\ readLE021 8 m 0x61758w = SOME v /\
   bareStateL3021 m ((10 =+ 0x6112aw) regs) 0x1112ew st ==>
   bareStateL3021 m ((10 =+ v) regs) 0x11132w (Next st) /\ hostFrameL3021 st (Next st)”,
 fatal_load (vmRootFatalFetch “0x1112ew:word64” “riscv$Word 0x62e53503w” “4w:word64”) (EVAL “Decode 0x62e53503w”) `0x61758w`);

val get_stream = prove(
 “!m ex regs st p v. vmRootFatalCode021 m ex /\ readLE021 8 m p = SOME v /\
   bareStateL3021 m ((10 =+ p) regs) 0x11132w st ==>
   bareStateL3021 m ((10 =+ v) regs) 0x11134w (Next st) /\ hostFrameL3021 st (Next st)”,
 fatal_load (vmRootFatalFetch “0x11132w:word64” “Half 0x6108w” “2w:word64”) (EVAL “DecodeRVC 0x6108w”) `p`);

val global_pc = prove(
 “!m ex regs st. vmRootFatalCode021 m ex /\
   bareStateL3021 m regs 0x1112aw st ==>
   bareStateL3021 m ((10 =+ 0x6112aw) regs) 0x1112ew (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootFatalStep “0x1112aw:word64” “0x00050517w:word32” false);
val fmt_pc = prove(
 “!m ex regs st. vmRootFatalCode021 m ex /\
   bareStateL3021 m regs 0x11134w st ==>
   bareStateL3021 m ((11 =+ 0x5d134w) regs) 0x11138w (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootFatalStep “0x11134w:word64” “0x0004c597w:word32” false);
val fmt_add = prove(
 “!m ex regs st. vmRootFatalCode021 m ex /\
   bareStateL3021 m ((11 =+ 0x5d134w) regs) 0x11138w st ==>
   bareStateL3021 m ((11 =+ 0x5cd16w) regs) 0x1113cw (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootFatalStep “0x11138w:word64” “0xbe258593w:word32” false);
val msg_pc = prove(
 “!m ex regs st. vmRootFatalCode021 m ex /\
   bareStateL3021 m regs 0x1113cw st ==>
   bareStateL3021 m ((12 =+ 0x5b13cw) regs) 0x11140w (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootFatalStep “0x1113cw:word64” “0x0004a617w:word32” false);
val msg_add = prove(
 “!m ex regs st. vmRootFatalCode021 m ex /\
   bareStateL3021 m ((12 =+ 0x5b13cw) regs) 0x11140w st ==>
   bareStateL3021 m ((12 =+ 0x5b010w) regs) 0x11144w (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootFatalStep “0x11140w:word64” “0xed460613w:word32” false);
val call_pc = prove(
 “!m ex regs st. vmRootFatalCode021 m ex /\
   bareStateL3021 m regs 0x11144w st ==>
   bareStateL3021 m ((1 =+ 0x4f144w) regs) 0x11148w (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootFatalStep “0x11144w:word64” “0x0003e097w:word32” false);
val call_jump = prove(
 “!m ex regs st. vmRootFatalCode021 m ex /\
   bareStateL3021 m ((1 =+ 0x4f144w) regs) 0x11148w st ==>
   bareStateL3021 m ((1 =+ 0x1114cw) regs) 0x4f710w (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootFatalStep “0x11148w:word64” “0x5cc080e7w:word32” false);

val _ = solve "vm_root_fprintf_segment"
 (rpt gen_tac >> strip_tac >>
  MAP_EVERY (fn th => drule_all th >> strip_tac)
    [global_pc,get_ptr,get_stream,fmt_pc,fmt_add,msg_pc,msg_add,call_pc,call_jump] >>
  rewrite_tac (FUNPOW_SUC :: CONJUNCT1 FUNPOW ::
     map (numLib.num_CONV o numSyntax.term_of_int) (List.tabulate(9,fn i => i+1))) >>
  fs [hostFrameL3021_def,bareStateL3021_def,combinTheory.UPDATE_def]);
