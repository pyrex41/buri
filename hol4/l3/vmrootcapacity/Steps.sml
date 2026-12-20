val updates =
 projections “tickClock () s” [tickClock_def] [] @
 projections “incrInstret () s” [incrInstret_def] [] @
 projections “write'PC a s” [write'PC_def] [“PC”] @
 projections “write'NextFetch v s” [write'NextFetch_def] [“NextFetch”] @
 projections “write'gpr (a,n) s” [write'gpr_def] [“λs. GPR r s”];
val changed = prove(
 “(!s a. PC (write'PC a s) = a) /\
  (!s v. NextFetch (write'NextFetch v s) = v) /\
  (!s r. GPR r (write'gpr (2w,6w) s) = if r = 6w then 2w else GPR r s)”,
 simp [PC_def,write'PC_def,NextFetch_def,write'NextFetch_def,
       GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def] >> rw [] >> gvs []);
val write_reg = prove(
 “!s a n r. n <> 0w ==> GPR r (write'gpr (a,n) s) = if r = n then a else GPR r s”,
 rpt gen_tac >> strip_tac >> Cases_on `r = n` >> Cases_on `r = 0w` >>
 gvs [GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def]);

fun rootFetch pc raw len = prove(
 “!m ex regs st. vmRootCapacityCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [vmRootCapacityCode021_def,vmRootCapacityBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val root_add = prove(
 “!m ex regs st. vmRootCapacityCode021 m ex /\ bareStateL3021 m regs 0x110d8w st ==>
   bareStateL3021 m ((12 =+ regs 13 + 1w) regs) 0x110dcw (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (rootFetch “0x110d8w:word64” “riscv$Word 0x00168613w” “4w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x00168613w”,Run_def,dfn'ADDI_def,
        in32BitMode_def,curArch_def,architecture_def,write'GPR_def,quiet,changed,
        write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]));

val root_move = prove(
 “!m ex regs st. vmRootCapacityCode021 m ex /\ bareStateL3021 m regs 0x110dcw st ==>
   bareStateL3021 m ((18 =+ regs 11) regs) 0x110dew (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (rootFetch “0x110dcw:word64” “Half 0x892ew” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x892ew”,Run_def,
        dfn'ADDI_def,dfn'ADD_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]));

val root_branch = prove(
 “!m ex regs st. vmRootCapacityCode021 m ex /\ bareStateL3021 m regs 0x110dew st ==>
   bareStateL3021 m regs (if regs 14 >=+ regs 12 then 0x1110cw else 0x110e2w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (rootFetch “0x110dew:word64” “riscv$Word 0x02c77763w” “4w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 14 >=+ regs 12` >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x02c77763w”,Run_def,
        dfn'BGEU_def,branchTo_def,in32BitMode_def,curArch_def,architecture_def,
        quiet,changed,timer_fields] @ updates));
