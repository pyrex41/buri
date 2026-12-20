val run_suc = prove(
 “!n m ex pc regs.
   byteRun021 (SUC n) m ex pc regs =
   case byteRun021 1 m ex pc regs of NONE => NONE
   | SOME (a,r) => byteRun021 n m ex a r”,

 rpt gen_tac >> Cases_on `fetchBytes021 m ex pc` >>
 once_rewrite_tac [numLib.num_CONV “1”] >> simp [byteRun021_def] >>
 Cases_on `rv_step (readLE021 8 m) x pc regs` >> simp [] >> Cases_on `x'` >> simp [byteRun021_def]);

val frame_trans = prove(
 “!a b c. hostFrameL3021 a b /\ hostFrameL3021 b c ==> hostFrameL3021 a c”,
 simp [hostFrameL3021_def]);

val site_rules = map (fn th => REWRITE_RULE [simSiteL3021_def] (SPEC_ALL th))
 [checked_move_in,checked_operand,checked_tags,checked_mask,checked_tag_guard,
  checked_xor_args,checked_add_or_borrow,checked_carry_or_sub,checked_xor_result,
  checked_shift,checked_overflow,checked_fit_guard,checked_save,checked_move_out,
  checked_return_address,checked_return];

val body_step = prove(
 “!sub m ex pc regs st dest post.
    fullBlock021 sub m ex /\ bodyPC021 sub pc /\ bareStateL3021 m regs pc st /\
    byteRun021 1 m ex pc regs = SOME (dest,post) ==>
    bareStateL3021 m post dest (Next st) /\ hostFrameL3021 st (Next st)”,
 simp [bodyPC021_def] >> rpt gen_tac >> strip_tac >> gvs [] >>
 FIRST (map (fn th => drule_all th >> simp []) site_rules));

val follow_body = prove(
 “!n sub m ex pc regs st.
   fullBlock021 sub m ex /\ bareStateL3021 m regs pc st /\ covered021 n sub m ex pc regs ==>
   ?dest post. byteRun021 n m ex pc regs = SOME (dest,post) /\
       bareStateL3021 m post dest (FUNPOW Next n st) /\ hostFrameL3021 st (FUNPOW Next n st)”,
 Induct >- simp [byteRun021_def,hostFrameL3021_def] >>
 rpt gen_tac >> simp [covered021_def] >>
 Cases_on `byteRun021 1 m ex pc regs` >> simp [] >>
 PairCases_on `x` >> simp [run_suc,FUNPOW] >> strip_tac >>
 drule_all body_step >> strip_tac >>
 first_x_assum (qspecl_then [`sub`,`m`,`ex`,`x0`,`x1`,`Next st`] mp_tac) >>
 simp [] >> metis_tac [frame_trans]);
