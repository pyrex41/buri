val layout_tag = prove(
 ``!x:word64. (x=1w \/ x=3w \/ x=5w \/ x=6w) <=>
              (w2n x=1 \/ w2n x=3 \/ w2n x=5 \/ w2n x=6)``,
 gen_tac >> metis_tac[w2n_11,EVAL ``w2n (1w:word64)``,EVAL ``w2n (3w:word64)``,
                       EVAL ``w2n (5w:word64)``,EVAL ``w2n (6w:word64)``]);
val _ = solve "layout_copy_tags"
 (simp[copy021_tagged_def,copy021_ptr_def,tags021_ptr_def,
       tags021_is_ptr_def,tags021_tag3_def,layout_tag]);
val layout_mask = prove(
 ``!n. ((n2w n:word64) && 15w) = n2w (n MOD 16)``,
 gen_tac >> mp_tac (Q.SPECL [`4`,`n`] (INST_TYPE [alpha |-> ``:64``] WORD_AND_EXP_SUB1)) >> simp[]);
val layout_kind = prove(
 ``!x:word64. w2n (x && 15w) = w2n x MOD 16``,
 gen_tac >> mp_tac (AP_TERM ``w2n:word64 -> num`` (Q.SPEC `w2n (x:word64)` layout_mask)) >>
 simp[w2n_n2w] >> strip_tac >> irule LESS_TRANS >> qexists_tac `16` >> simp[]);
val layout_sum = prove(
 ``!x y:word64. ((x << 8) + ((y && 15w) << 3) + 7w =
   (((x << 8) || ((y && 15w) << 3)) || 7w)) /\
    ((x << 8) + ((y && 15w) << 3) + 7w + 128w =
   ((((x << 8) || ((y && 15w) << 3)) || 7w) || 128w))``,
 rpt gen_tac >>
 `((x << 8) + ((y && 15w) << 3)) = ((x << 8) || ((y && 15w) << 3))` by
    (irule WORD_ADD_OR >> blastLib.BBLAST_TAC) >>
 pop_assum SUBST1_TAC >> conj_tac
 >- (irule WORD_ADD_OR >> blastLib.BBLAST_TAC)
 >> dep_rewrite.DEP_REWRITE_TAC [WORD_ADD_OR] >> blastLib.BBLAST_TAC);
val _ = solve "layout_object_header"
 (conj_tac
  >- (rewrite_tac[sizes021_kind_def,sizes021_size_def,headers021_type_def,
                  headers021_size_def,layout_kind,w2n_lsr] >> simp[])
  >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`n2w n`,`n2w k`] layout_sum) >>
  rewrite_tac[layout_mask] >> Cases_on `shared` >>
  simp[sizes021_header_def,headers021_pack_def,headers021_header_def,
       word_lsl_n2w,word_add_n2w,WORD_OR_ASSOC]);
