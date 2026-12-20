open buriL3VmRootFatalDraftTheory;
val realloc_steps_normalize = prove(
 “!st:riscv_state. FUNPOW Next 9 (Next st) = FUNPOW Next 10 st”,
 rpt gen_tac >>
 rewrite_tac [GSYM (EVAL “9 + 1”),FUNPOW_ADD,numLib.num_CONV “1”,
              FUNPOW_SUC,FUNPOW]);
val _ = solve "vm_root_null_to_fprintf_entry"
 (rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`] checked_vm_root_branch_a) >>
  impl_tac >- ASM_REWRITE_TAC [] >> ASM_REWRITE_TAC [] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`regs`,`Next st`,`p`,`stream`]
    checked_vm_root_fprintf_segment) >>
  impl_tac >- ASM_REWRITE_TAC [] >> ASM_REWRITE_TAC [] >>
  strip_tac >>
  ASM_REWRITE_TAC [GSYM realloc_steps_normalize] >>
  gvs [hostFrameL3021_def]);

Definition reallocJointMem021_def:
 reallocJointMem021 =
   (0x110fcw =+ SOME 0x1dw)
     ((0x110fdw =+ SOME 0xc5w) fatalWitnessMem021)
End
Definition reallocJointState021_def:
 reallocJointState021 =
   (fatalWitnessState021 reallocJointMem021 0x110fcw) with <| done := F |>
End

val first_read = prove(
 “readLE021 8 reallocJointMem021 0x61758w = SOME 0x70000w”, EVAL_TAC);
val second_read = prove(
 “readLE021 8 reallocJointMem021 0x70000w = SOME 0x80000w”, EVAL_TAC);

val universal = DB.fetch "-" "checked_vm_root_null_to_fprintf_entry";
val universal_instance = Q.SPECL
 [`reallocJointMem021`,`K T`,`(K (0w:word64):num->word64)`,`reallocJointState021`,
  `0x70000w`,`0x80000w`] universal;
val setup_term = fst (dest_imp (concl universal_instance));
val joint_setup = prove(setup_term,
 simp [reallocJointMem021_def,reallocJointState021_def,
       vmRootBranchA021_def,vmRootFatalCode021_def,vmRootFatalBytes021_def,
       fatalWitnessMem021_def,fatalBaseMap021_def,fatalWitnessState021_def,
       bareStateL3021_def,maskedL3021_def,PC_def,NextFetch_def,
       GPR_def,gpr_def,MCSR_def,readLE021_def,storeLE021_def,
       combinTheory.UPDATE_def,first_read,second_read]);
val universal_result = MP universal_instance joint_setup;
val joint_memory = List.last (CONJUNCTS universal_result);
val _ = solve "vm_root_null_fprintf_joint_witness"
 (map_every qexists_tac
   [`reallocJointMem021`,`K T`,`K 0w`,
    `reallocJointState021`,`0x70000w`,`0x80000w`] >>
  PURE_REWRITE_TAC [first_read,second_read] >>
  rpt conj_tac >>
  (TRY (ACCEPT_TAC joint_memory) >>
   simp [reallocJointMem021_def,vmRootBranchA021_def,
        vmRootFatalCode021_def,vmRootFatalBytes021_def,
        fatalWitnessMem021_def,fatalBaseMap021_def,
        reallocJointState021_def,fatalWitnessState021_def,bareStateL3021_def,
        maskedL3021_def,PC_def,NextFetch_def,GPR_def,gpr_def,MCSR_def,
        readLE021_def,storeLE021_def,combinTheory.UPDATE_def,
        first_read,second_read]));
