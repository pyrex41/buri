val exit_outside = prove(
 “!a p m v. 8 <= w2n (p - a) ==> storeLE021 SOME m a v p = m p”,
 rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);

val exit_keep = prove(
 “!sub m ex fp v. exitCode021 sub m ex /\ exitLayout021 sub fp ==>
    exitCode021 sub (storeLE021 SOME m (fp + 32w) v) ex /\
    (fp + 32w) && 7w = 0w”,
 rpt gen_tac >> simp [exitCode021_def,exitLayout021_def,exitBytes021_def] >>
 strip_tac >> simp [exit_outside] >>
 qpat_x_assum ‘7w && fp = 0w’ mp_tac >> blastLib.BBLAST_TAC);

val exit_readback = prove(
 “!m fp v.
    readLE021 8 (storeLE021 SOME m (fp + 32w) v) (fp + 32w) = SOME v /\
    readLE021 8 (storeLE021 SOME m (fp + 32w) v) fp = readLE021 8 m fp”,
 simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC);

val save_result =
 let val fetch = exitFetch “254w:word64” “Half 0xf008w” “2w:word64”
 in solve "save_result"
   (rpt gen_tac >> strip_tac >>
    drule_all fetch >> strip_tac >>
    mp_tac (Q.SPECL [`sub`,`m`,`ex`,`regs 8`,`regs 10`] exit_keep) >>
    simp [] >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    mp_tac (Q.SPECL [`s`,`8w`,`32w`,`10w`,`regs 8 + 32w`,`regs 10`] sd_frame) >>
    simp [] >> strip_tac >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0xf008w”,asSImm12_def,
           Run_def,quiet,changed,timer_fields,mem_fields,exit_readback] @ updates) >>
    match_mp_tac store_agree >> fs [])
 end;
