fun runStackFetch pc raw len = prove(
 “!m ex regs st. runStackCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runStackCode021_def,runStackBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);
val run_adjust = prove(
 “!m ex regs st. runStackCode021 m ex /\ bareStateL3021 m regs 0x1da80w st ==>
   bareStateL3021 m ((2 =+ (regs 2 - 176w)) regs) 0x1da82w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (runStackFetch “0x1da80w:word64” “Half 0x7171w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def, LET_THM, clean_fields,EVAL “DecodeRVC 0x7171w”,Run_def,dfn'ADDI_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

fun runLimitFetch pc raw len = prove(
 “!m ex regs st. runLimitCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runLimitCode021_def,LET_THM] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val _ = solve "run_limit"
 (rpt gen_tac >> strip_tac >>
 drule_all (runLimitFetch “0x1da90w:word64” “riscv$Word 0x09400613w” “4w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x09400613w”,Run_def,dfn'ADDI_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

(* One parametrised C.SDSP step for each decoded save. The successor
   retains the same code and the same stack base. *)
fun runStore (pc,ins,rd,off) =
 let fun word bits i = wordsSyntax.mk_word (Arbnum.fromInt i,Arbnum.fromInt bits)
     val addr = word 64 pc
     val next = word 64 (pc+2)
     val bits = word 16 ins
     val d = word 5 rd
     val idx = numSyntax.term_of_int rd
     val imm = word 12 off
     val disp = word 64 off
     val fetch = runStackFetch addr “Half ^bits” “2w:word64”
 in prove(
 “!m ex regs st. runStackCode021 m ex /\ regs 2 && 7w = 0w /\
    (!p. ex p ==> 176 <= w2n (p - regs 2)) /\
    bareStateL3021 m regs ^addr st ==>
    runStackCode021 (storeLE021 SOME m (regs 2 + ^disp) (regs ^idx)) ex /\
    bareStateL3021 (storeLE021 SOME m (regs 2 + ^disp) (regs ^idx)) regs ^next (Next st) /\
    (Next st).MEM8 = storeLE021 I st.MEM8 (regs 2 + ^disp) (regs ^idx) /\
    (Next st).procID = st.procID /\ (Next st).done = st.done /\
    (Next st).c_ExitCode = st.c_ExitCode”,
 rpt gen_tac >> strip_tac >> conj_tac
 >- (irule run_code >> qexists_tac `m` >> simp [] >> rpt strip_tac >>
     `176 <= w2n (p - regs 2)` by metis_tac [] >> simp [run_keep])
 >> drule_all fetch >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`s`,`2w`,`^imm`,`^d`,`regs 2 + ^disp`,`regs ^idx`] sd_frame) >>
 simp [run_align] >> strip_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^bits”,asSImm12_def,Run_def,
        quiet,changed,timer_fields,mem_fields] @ updates) >>
 match_mp_tac store_agree >> fs [])
 end;

val runStores = map runStore
 [(0x1da82,0xf506,1,168),(0x1da84,0xf122,8,160),
  (0x1da86,0xed26,9,152),(0x1da88,0xe94a,18,144),
  (0x1da8a,0xe54e,19,136),(0x1da8c,0xe152,20,128),(0x1da8e,0xfcd6,21,120)];
