val vm_root_prefix = solve "vm_root_prefix"
 (rpt gen_tac >> strip_tac >>
  drule_all checked_vm_root_frame >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  `!p. ex p ==> vmRootFrameMem021 SOME m regs p = m p`
   by (rpt strip_tac >> first_assum irule >>
       fs [vmRootFrameLayout021_def,vmRootFrameWrite021_def,NOT_LESS]) >>
  `vmRootFieldsCode021 (vmRootFrameMem021 SOME m regs) ex /\
   vmRootCapacityCode021 (vmRootFrameMem021 SOME m regs) ex`
    by (fs [vmRootFieldsCode021_def,vmRootCapacityCode021_def] >>
        conj_tac >> irule bytes_keep >> qexists_tac `m` >> simp []) >>
  `readLE021 8 (vmRootFrameMem021 SOME m regs) (vm + 0x140w) = readLE021 8 m (vm + 320w) /\
   readLE021 8 (vmRootFrameMem021 SOME m regs) (vm + 0x148w) = readLE021 8 m (vm + 328w) /\
   readLE021 8 (vmRootFrameMem021 SOME m regs) (vm + 0x138w) = readLE021 8 m (vm + 312w)`
   by (rpt conj_tac >> irule keep8 >> rpt strip_tac >>
       qpat_x_assum `!p. ~vmRootFrameWrite021 _ _ ==> _` irule >>
       fs [vmRootPrefixFieldsOutsideFrame021_def] >>
       first_x_assum (qspec_then `i` mp_tac) >> simp []) >>
  mp_tac (Q.SPECL [`vmRootFrameMem021 SOME m regs`,`ex`,
    `(8 =+ regs 10) ((2 =+ vmRootFrameBase021 (regs 2)) regs)`,
    `FUNPOW Next 6 st`,`vm`,`root13`,`root14`,`root10`] checked_vm_root_fields) >>
  impl_tac >- simp [combinTheory.UPDATE_def] >> PURE_REWRITE_TAC [LET_THM,hostFrameL3021_def] >> BETA_TAC >> strip_tac >>
  mp_tac (Q.SPECL [`vmRootFrameMem021 SOME m regs`,`ex`,
    `(10 =+ root10) ((14 =+ root14) ((13 =+ root13)
      ((8 =+ regs 10) ((2 =+ vmRootFrameBase021 (regs 2)) regs))))`,
    `FUNPOW Next 3 (FUNPOW Next 6 st)`] checked_vm_root_capacity) >>
  impl_tac >- simp [combinTheory.UPDATE_def] >> PURE_REWRITE_TAC [LET_THM,hostFrameL3021_def] >> BETA_TAC >> strip_tac >>
  `(MCSR st).mtohost = 0w` by fs [bareStateL3021_def] >>
  `(MCSR (FUNPOW Next 6 st)).mtohost = 0w` by fs [bareStateL3021_def] >>
  `FUNPOW Next 12 st = FUNPOW Next 3 (FUNPOW Next 3 (FUNPOW Next 6 st))`
    by simp [GSYM FUNPOW_ADD] >>
  gvs [combinTheory.UPDATE_def]);
