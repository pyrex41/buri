val return_aligned = prove(
 “!x:word64. ~word_bit 0 (0xFFFFFFFFFFFFFFFEw && x)”,blastLib.BBLAST_TAC);

val one_bit = prove(
 “!b. (bitstring$v2w [b]:word64) = if b then 1w else 0w”,
 Cases >> EVAL_TAC);

val write_reg = prove(
 “!s a n r. n <> 0w ==>
    GPR r (write'gpr (a,n) s) = if r = n then a else GPR r s”,
 rpt gen_tac >> strip_tac >> Cases_on `r = n` >> Cases_on `r = 0w` >>
 gvs [GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def]);

fun fetchAt sub pc ins len =
 prove(“!m ex regs st. fullBlock021 ^sub m ex /\ bareStateL3021 m regs ^pc st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result ^ins,s) /\
       bareStateL3021 m regs ^pc s /\
       hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 qpat_x_assum `fullBlock021 _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [fullBlock021_def,installed021_def,bytesAdd021_def,bytesSub021_def]) >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val fetchTables = (installedFetch true,installedFetch false);

fun siteTac index isSub =
 let val sub = if isSub then T else F
     val f = List.nth (if isSub then #1 fetchTables else #2 fetchTables,index)
     val pc = rand (lhs (concl f))
     val ins = rand (rhs (concl f))
     val compressed = aconv (rhs (concl (EVAL “^ins && 3w = 3w”))) F
     val (raw,len,decoded) =
       if compressed then (“Half (w2w ^ins)”,“2w:word64”, EVAL “DecodeRVC ^(rhs (concl (EVAL “w2w ^ins:word16”)))”)
       else (“riscv$Word ^ins”,“4w:word64”, EVAL “Decode ^ins”)
     val fetch = fetchAt sub pc raw len
     val inst = DISCH_ALL (CONJUNCT1 (REWRITE_RULE [fullBlock021_def]
                           (ASSUME “fullBlock021 ^sub m ex”)))
 in
   simp [simSiteL3021_def,entry_pc021_def] >> rpt gen_tac >> strip_tac >>
   imp_res_tac fetch >> imp_res_tac inst >> imp_res_tac (DISCH_ALL f) >>
   fs [inst,DISCH_ALL f,byteRun021_compute,rv_step_def,EVAL “rv_decode ^ins”,LET_THM] >>
   gvs [DISCH_ALL f,rv_step_def,EVAL “rv_decode ^ins”,LET_THM,byteRun021_compute,bareStateL3021_def,hostFrameL3021_def] >>
   (if index = 3 orelse index = 16 then load_tac (index = 3) else ALL_TAC) >>
   (if index = 6 then Cases_on `regs 5 = 0w`
    else if index = 13 then Cases_on `regs 28 = 0w`
    else ALL_TAC) >>
   simp ([Next_def, LET_THM, clean_fields,decoded,Run_def,dfn'ADD_def,
          dfn'SUB_def,dfn'ANDI_def,dfn'OR_def,dfn'XOR_def,dfn'SRLI_def,
          dfn'BNE_def,dfn'SLTU_def,dfn'JALR_def,branchTo_def,
          in32BitMode_def,curArch_def,architecture_def,
          write'GPR_def,quiet,changed,return_aligned,one_bit,write_reg,timer_fields] @ updates) >>
   TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >>
        rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;

fun body id index = solve id (Cases THENL [siteTac index true,siteTac index false]);
