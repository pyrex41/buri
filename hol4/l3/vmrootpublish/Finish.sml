val _ = solve "vm_root_publish_composed"
 (rpt gen_tac >> strip_tac >>
  drule_all publish_execution >>
  mp_tac (Q.SPECL [`r 8 + 312w`,`r 8 + 320w`,`r 10 + (r 13 << 3)`] pub_three) >>
  simp [] >> strip_tac >> simp [LET_THM,pub_read_skip,pub_read_same]);
