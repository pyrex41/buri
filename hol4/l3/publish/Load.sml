val publish_align = prove(
 “!a:word64. 7w && (a + 16w) = 7w && a /\ 7w && (a + 24w) = 7w && a”,
 blastLib.BBLAST_TAC);

fun publishLoad name ins a v imm =
 let fun tac sub =
   let val (fetch,decoded) = pubFetch name sub ins
   in
    rpt gen_tac >> strip_tac >> imp_res_tac fetch >>
    fs [publishSite021_def,bareStateL3021_def,hostFrameL3021_def] >>
    mp_tac (Q.SPECL [`s`,`8w`,imm,`1w`,a,v] ld_frame) >>
    mp_tac (Q.SPECL [`m`,a,v,`s`] alignedReadL3021) >>
    mp_tac (Q.SPEC a align_bits) >>
    simp [publish_align] >> rpt disch_tac >>
    simp ([Next_def, LET_THM, clean_fields,decoded,Run_def,write'GPR_def,
           quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >>
    rw [] >> gvs [] >> metis_tac [n2w_w2n]
   end
 in solve name (Cases THENL [tac T,tac F]) end;

val read_first = publishLoad "read_first" “0x01043083w:word32” `regs 8 + 16w` `x` `16w`;
val read_second = publishLoad "read_second" “0x01843083w:word32” `regs 8 + 24w` `y` `24w`;
