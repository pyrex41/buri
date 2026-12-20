fun raiseStore (pc,ins,rd,off) =
 let fun word bits i = wordsSyntax.mk_word (Arbnum.fromInt i,Arbnum.fromInt bits)
     val addr = word 64 pc
     val next = word 64 (pc+2)
     val bits = word 16 ins
     val d = word 5 rd
     val idx = numSyntax.term_of_int rd
     val imm = word 12 off
     val disp = word 64 off
     val fetch = raiseFetch addr “Half ^bits” “2w:word64”
 in prove(
 “!m ex regs st. raiseFrameCode021 m ex /\ regs 2 && 7w = 0w /\
    (!p. ex p ==> 40 <= w2n (p - (regs 2 + 8w))) /\
    bareStateL3021 m regs ^addr st ==>
    raiseFrameCode021 (storeLE021 SOME m (regs 2 + ^disp) (regs ^idx)) ex /\
    bareStateL3021 (storeLE021 SOME m (regs 2 + ^disp) (regs ^idx)) regs ^next (Next st) /\
    (Next st).MEM8 = storeLE021 I st.MEM8 (regs 2 + ^disp) (regs ^idx) /\
    (Next st).procID = st.procID /\ (Next st).done = st.done /\
    (Next st).c_ExitCode = st.c_ExitCode”,
 rpt gen_tac >> strip_tac >> conj_tac
 >- (irule raise_code_keep >> qexists_tac `m` >> simp [] >> rpt strip_tac >>
     `40 <= w2n (p - (regs 2 + 8w))` by metis_tac [] >> fs [raise_keep_sp])
 >> drule_all fetch >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`s`,`2w`,`^imm`,`^d`,`regs 2 + ^disp`,`regs ^idx`] sd_frame) >>
 simp [raise_align] >> strip_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^bits”,asSImm12_def,Run_def,
        quiet,changed,timer_fields,mem_fields] @ updates) >>
 match_mp_tac store_agree >> fs [])
 end;
val raise_store_ra = raiseStore (0x1c502,0xf406,1,40);
val raise_store_s0 = raiseStore (0x1c504,0xf022,8,32);
val raise_store_s1 = raiseStore (0x1c506,0xec26,9,24);
val raise_store_s2 = raiseStore (0x1c508,0xe84a,18,16);
val raise_store_message = raiseStore (0x1c512,0xe432,12,8);
