val hdrBits = prove(
  ``!(t:word4) (s:56 word) b.
    let h = ((w2w s:word64) << 8) || ((w2w t:word64) << 3) || 7w ||
             (if b then (1w << 7) else 0w) in
    h && 7w = 7w /\ (h >>> 3) && 15w = w2w t /\
    ((h && (1w << 7) <> 0w) = b) /\ h >>> 8 = w2w s``,
  rpt gen_tac >> Cases_on `b` >> simp_tac bool_ss [LET_THM] >> blastLib.BBLAST_TAC);

val hdrPack = prove(
  ``!ty sz b. ty < 16 ==> headers021_pack ty sz b =
    ((w2w (n2w sz:56 word):word64) << 8) ||
    ((w2w (n2w ty:word4):word64) << 3) || 7w ||
    (if b then (1w << 7) else 0w)``,
  rpt strip_tac >>
  `(n2w ty:word64) = w2w (n2w ty:word4)` by simp [w2w_def,LESS_MOD] >>
  `((n2w sz:word64) << 8) = ((w2w (n2w sz:56 word):word64) << 8)` by
    (mp_tac (Q.SPEC `(n2w sz:word64)` (prove(
      ``!x:word64. x << 8 = (w2w (w2w x:56 word):word64) << 8``, blastLib.BBLAST_TAC))) >>
     simp [w2w_n2w]) >>
  simp [headers021_pack_def, headers021_header_def]);


val hdrExtract = prove(
  #2 (valOf (List.find (fn (n,_) => n = "headers_extract") goals)),
  rpt gen_tac >> strip_tac >>
  `sz MOD headers021_limit = sz <=> sz < headers021_limit` by
    (`0 < headers021_limit` by simp [headers021_limit_def] >>
     metis_tac [MOD_LESS,LESS_MOD]) >>
  asm_simp_tac bool_ss [LET_THM,headers021_is_header_def,headers021_type_def,
       headers021_shared_def,headers021_size_def,hdrPack] >>
  mp_tac (Q.SPECL [`(n2w ty:word4)`,`(n2w sz:56 word)`,`shared`] hdrBits) >>
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  fs [w2n_w2w,headers021_limit_def,LESS_MOD]);
val _ = solve "headers_extract" (ACCEPT_TAC hdrExtract);

val hdrRebuild = prove(
  ``!h. headers021_is_header h ==>
    headers021_pack (headers021_type h) (headers021_size h) (headers021_shared h) = h``,
  simp [headers021_pack_def,headers021_header_def,headers021_type_def,headers021_size_def,
        headers021_shared_def,headers021_is_header_def] >> gen_tac >> IF_CASES_TAC >> blastLib.FULL_BBLAST_TAC);

val _ = solve "headers_unique_encoding"
 (rpt gen_tac >> strip_tac >> eq_tac
  >- (strip_tac >> gvs [] >>
      mp_tac (Q.SPECL [`ty`,`sz`,`shared`] hdrExtract) >> simp [LESS_MOD])
  >> strip_tac >> mp_tac (Q.SPEC `h` hdrRebuild) >> ASM_REWRITE_TAC []);
