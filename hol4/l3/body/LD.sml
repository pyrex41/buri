val ld_frame = prove(
 “!st src imm d a v.
   (MCSR st).mcpuid.ArchBase = 2w /\ (MCSR st).mstatus.VM = 0w /\
   GPR src st + sw2sw imm = a /\ ((2 >< 0) a :word3) = 0w /\
   MEM ((63 >< 3) a) st = v ==>
   dfn'LD (d,src,imm) st = write'GPR (v,d) st”,
 rpt gen_tac >> strip_tac >> fs [WORD_ADD_COMM] >>
 simp [dfn'LD_def,in32BitMode_def,curArch_def,architecture_def,
       translateAddr_def,vmType_def,LET_THM,rawReadData_def]);

val align_bits = prove(
 “!a:word64. a && 7w = 0w ==> ((2 >< 0) a : word3) = 0w”,blastLib.BBLAST_TAC);

fun load_tac operand =
 let val a = if operand then `regs 8 + 24w` else `regs 8`
     val inst = if operand then [`s`,`8w`,`24w`,`11w`,a,`x`]
                else [`s`,`8w`,`0w`,`6w`,a,`x`]
 in Cases_on (if operand then `(regs 8 + 24w) && 7w = 0w` else `regs 8 && 7w = 0w`) >>
    gvs [] >>
    Cases_on (if operand then `readLE021 8 m (regs 8 + 24w)` else `readLE021 8 m (regs 8)`) >>
    gvs [] >>
    mp_tac (Q.SPECL inst ld_frame) >>
    mp_tac (Q.SPECL [`m`,a,`x`,`s`] alignedReadL3021) >>
    mp_tac (Q.SPEC a align_bits) >>
    simp [] >> rpt disch_tac
 end;
