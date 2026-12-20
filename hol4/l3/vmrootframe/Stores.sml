fun rootStore (pc,ins,rd,off) =
 let fun word bits i = wordsSyntax.mk_word (Arbnum.fromInt i,Arbnum.fromInt bits)
     val addr = word 64 pc
     val next = word 64 (pc+2)
     val bits = word 16 ins
     val d = word 5 rd
     val idx = numSyntax.term_of_int rd
     val imm = word 12 off
     val disp = word 64 off
     val fetch = rootFetch addr “Half ^bits” “2w:word64”
 in prove(
 “!m ex regs st. vmRootFrameCode021 m ex /\ regs 2 && 7w = 0w /\
    (!p. ex p ==> 32 <= w2n (p - regs 2)) /\
    bareStateL3021 m regs ^addr st ==>
    vmRootFrameCode021 (storeLE021 SOME m (regs 2 + ^disp) (regs ^idx)) ex /\
    bareStateL3021 (storeLE021 SOME m (regs 2 + ^disp) (regs ^idx)) regs ^next (Next st) /\
    (Next st).MEM8 = storeLE021 I st.MEM8 (regs 2 + ^disp) (regs ^idx) /\
    (Next st).procID = st.procID /\ (Next st).done = st.done /\
    (Next st).c_ExitCode = st.c_ExitCode”,
 rpt gen_tac >> strip_tac >> conj_tac
 >- (irule root_code_keep >> qexists_tac `m` >> simp [] >> rpt strip_tac >>
     `32 <= w2n (p - regs 2)` by metis_tac [] >> fs [root_keep])
 >> drule_all fetch >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`s`,`2w`,`^imm`,`^d`,`regs 2 + ^disp`,`regs ^idx`] sd_frame) >>
 simp [root_align] >> strip_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^bits”,asSImm12_def,Run_def,
        quiet,changed,timer_fields,mem_fields] @ updates) >>
 match_mp_tac store_agree >> fs [])
 end;
val rootStores = map rootStore
 [(0x110c2,0xec06,1,24),(0x110c4,0xe822,8,16),
  (0x110c6,0xe426,9,8),(0x110c8,0xe04a,18,0)];
