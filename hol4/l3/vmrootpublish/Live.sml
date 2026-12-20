(* Remove one outer store by proving its separation side condition. *)
fun live_remove th (asl,w) =
 let val inst = PART_MATCH (lhs o rand) th (lhs w)
 in (mp_tac inst >> impl_tac >- decide_tac >> disch_then SUBST1_TAC) (asl,w) end;

val vm_root_publish_live = solve "vm_root_publish_live"
 (rpt gen_tac >> strip_tac >>
  drule_all live_offsets >> strip_tac >>
  qpat_x_assum `vmRootLiveLayout021 _ _ _` (map_every assume_tac o CONJUNCTS o REWRITE_RULE [vmRootLiveLayout021_def]) >>
  mp_tac (Q.SPECL [`m`,`ex`,`r`,`st`] publish_execution) >>
  impl_tac >- (rpt conj_tac >> (FIRST_ASSUM ACCEPT_TAC ORELSE decide_tac)) >>
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  ASM_SIMP_TAC bool_ss [vmRootPublishMap021_def] >>
  rpt conj_tac
  >- (gen_tac >> strip_tac >> NTAC 3 (live_remove live_byte) >> simp [])
  >- (gen_tac >> strip_tac >>
      `w2n (r 10 + n2w (8 * i)) = w2n (r 10) + 8 * i` by metis_tac [] >>
      NTAC 3 (live_remove live_read_skip) >> simp [])
  >- (NTAC 2 (live_remove live_read_skip) >> simp [pub_read_same])
  >- (live_remove live_read_skip >> simp [pub_read_same])
  >- simp [pub_read_same]
  >- (NTAC 3 (live_remove live_read_skip) >> simp []));
