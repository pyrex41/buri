val vm_root_fast_branch = solve "vm_root_fast_branch"
 (rpt gen_tac >> strip_tac >>
  drule checked_vm_root_install_implies_six >> strip_tac >>
  drule_all checked_vm_root_prefix >>
  simp [LET_THM]);
