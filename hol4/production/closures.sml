val clo_tag = prove(
 ``!p:word64. p && 7w = 0w ==>
   (p || 5w) = p + 5w /\ ((p || 5w) && 7w) = 5w /\
   ((p || 5w) && ~~~7w) = p /\ (p || 5w) <> 26w``, gen_tac >> strip_tac >> conj_tac >- (irule (GSYM WORD_ADD_OR) >> pop_assum mp_tac >> blastLib.BBLAST_TAC) >> pop_assum mp_tac >> blastLib.BBLAST_TAC);
val clo_hdr = prove(
 ``!x:word64. ((((x << 8) || (6w << 3) || 7w) && 255w) = 55w) /\
   (((x << 8) || (6w << 3) || 7w) >>> 8 = (x << 8) >>> 8)``, gen_tac >> blastLib.BBLAST_TAC);
val clo_num = prove(
 ``!n. n < 2 ** 56 ==> w2n (((n2w n : word64) << 8) >>> 8) = n``,
 rw[] >> `n * 256 < dimword (:64)` by (simp[] >> decide_tac) >>
 simp[word_lsl_n2w,w2n_lsr,w2n_n2w,MULT_DIV] >> once_rewrite_tac [MULT_COMM] >> irule MULT_DIV >> decide_tac);
val clo_addr = prove(
 ``!p i. w2n p + 8 * i < 2 ** 64 ==>
    w2n (closure021_addr p i) = w2n p + 8 * i``,
 rw[] >> `8 * i < dimword (:64)` by (simp[] >> decide_tac) >>
 simp[closure021_addr_def,word_add_def,w2n_n2w]);
val clo_frame = prove(
 ``!xs p i h a. w2n p + 8 * (i + LENGTH xs) < 2 ** 64 /\
    (w2n a < w2n p + 8 * i \/ w2n p + 8 * (i + LENGTH xs) <= w2n a) ==>
    closure021_write p i xs h a = h a``,
 Induct_on `xs` >> simp[closure021_write_def] >>
 rpt gen_tac >> strip_tac >>
 `w2n (closure021_addr p i) = w2n p + 8 * i` by (irule clo_addr >> simp[] >> decide_tac) >>
 `a <> closure021_addr p i` by (strip_tac >> gvs[] >> decide_tac) >>
 qpat_x_assum `!p i h a. _` (fn th => dep_rewrite.DEP_REWRITE_TAC [th]) >>
 simp[] >> decide_tac);
val clo_lookup = prove(
 ``!xs p i h j. w2n p + 8 * (i + LENGTH xs) < 2 ** 64 /\ j < LENGTH xs ==>
   closure021_write p i xs h (closure021_addr p (i+j)) = EL j xs``,
 Induct_on `xs` >> simp[closure021_write_def] >>
 rpt gen_tac >> Cases_on `j` >> simp[ADD_CLAUSES] >> strip_tac
 >- (`w2n (closure021_addr p i) = w2n p + 8 * i` by (irule clo_addr >> simp[] >> decide_tac) >>
     dep_rewrite.DEP_REWRITE_TAC [clo_frame] >> simp[] >> decide_tac)
 >> `SUC (i+n) = SUC i + n` by decide_tac >> pop_assum SUBST1_TAC >> first_x_assum irule >> simp[] >> decide_tac);
val clo_read = prove(
 ``!xs p h j. w2n p + 8 * LENGTH xs < 2 ** 64 /\ j < LENGTH xs ==>
    closure021_write p 0 xs h (p + n2w (8*j)) = EL j xs``,
 metis_tac[closure021_addr_def,clo_lookup,ADD_CLAUSES]);
val _ = solve "closure_failure_and_frame"
 (qx_gen_tac `clalloc` >> rpt gen_tac >> Cases_on `clalloc (3+n)` >>
  simp[closure021_make_def,closure021_block_def] >>
  strip_tac >> gvs[] >>
  `x || 5w <> 26w` by metis_tac[clo_tag,WORD_AND_COMM] >> simp[] >>
  rpt strip_tac >> irule clo_frame >> simp[LENGTH_TAKE] >> decide_tac);
val clo_layout = prove(
 ``!p n hdr e c cs h. w2n p + 8 * (3+n) < 2 ** 64 /\ n <= LENGTH cs ==>
    let f = closure021_write p 0 (hdr::e::c::TAKE n cs) h in
    f p = hdr /\ f (p + 8w) = e /\ f (p + 16w) = c /\
    (!i. i < n ==> f (p + n2w (24 + 8*i)) = EL i cs)``,
 rpt gen_tac >> strip_tac >>
 qspecl_then [`hdr::e::c::TAKE n cs`,`p`,`h`] (fn th =>
   mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th) >> mp_tac (Q.SPEC `2` th) >>
   fs[LENGTH_TAKE] >> rpt strip_tac >> mp_tac (Q.SPEC `SUC (SUC (SUC i))` th)) clo_read >>
 simp[LENGTH_TAKE,EL_TAKE,MULT_CLAUSES,ADD_CLAUSES]);
val _ = solve "closure_layout_and_captures"
 (rpt gen_tac >> strip_tac >>
  qpat_x_assum `closure021_make _ _ _ _ _ _ = _` mp_tac >>
  simp[closure021_make_def] >> strip_tac >> gvs[closure021_fits_def,closure021_block_def] >>
  qspecl_then [`p`,`n`,`((n2w n:word64) << 8) || 55w`,`entry`,`code_post`,`caps_post`,`heap_post`] mp_tac clo_layout >>
  simp[] >> strip_tac >> fs[SIMP_RULE (srw_ss()) [] clo_hdr,clo_num] >>
  mp_tac (Q.SPEC `p` clo_tag) >> simp[] >> metis_tac[]);
