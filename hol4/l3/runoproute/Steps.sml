fun runOpRouteFetch pc raw len = prove(
 “!m ex regs st. runOpRouteCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runOpRouteCode021_def,runOpRouteBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun routeBranch pc raw len decoded test =
 let val fetch = runOpRouteFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >> Cases_on test >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'BEQ_def,dfn'BNE_def,
           in32BitMode_def,curArch_def,architecture_def,
           branchTo_def,quiet,changed,timer_fields] @ updates)
 end;

val route_mul = prove(
 “!m ex regs st. runOpRouteCode021 m ex /\ bareStateL3021 m regs 0x1f14ew st ==>
   bareStateL3021 m regs (if regs 14 = regs 11 then 0x1f736w else 0x1f152w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 routeBranch “0x1f14ew:word64” “riscv$Word 0x5eb70463w” “4w:word64”
   (EVAL “Decode 0x5eb70463w”) `regs 14 = regs 11`);

val route_li = prove(
 “!m ex regs st. runOpRouteCode021 m ex /\ bareStateL3021 m regs 0x1f152w st ==>
   bareStateL3021 m ((11 =+ 1w) regs) 0x1f154w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (runOpRouteFetch “0x1f152w:word64” “Half 0x4585w” “2w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x4585w”,Run_def,dfn'ADDI_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val route_sub = prove(
 “!m ex regs st. runOpRouteCode021 m ex /\ bareStateL3021 m regs 0x1f154w st ==>
   bareStateL3021 m regs (if regs 14 = regs 11 then 0x1f730w else 0x1f158w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 routeBranch “0x1f154w:word64” “riscv$Word 0x5cb70e63w” “4w:word64”
   (EVAL “Decode 0x5cb70e63w”) `regs 14 = regs 11`);

val route_add = prove(
 “!m ex regs st. runOpRouteCode021 m ex /\ bareStateL3021 m regs 0x1f158w st ==>
   bareStateL3021 m regs (if regs 14 = 0w then 0x1f15aw else 0x1f1f2w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 routeBranch “0x1f158w:word64” “Half 0xef49w” “2w:word64”
   (EVAL “DecodeRVC 0xef49w”) `regs 14 = 0w`);
