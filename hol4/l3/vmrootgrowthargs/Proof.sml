open buriL3VmRootCallerBounds021Theory;
open buriL3VmRootResources021Theory buriLunaVMRootRealloc021Theory;
val full_init_prefix = prove(
 “!m ex regs st. vmRootResourcesCode021 m ex /\ 0 < w2n (regs 14) /\
   bareStateL3021 m regs 0x110e2w st ==>
   bareStateL3021 m regs 0x110e8w (Next st) /\ hostFrameL3021 st (Next st)” ,
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`] checked_vm_root_resource_init) >>
 ASM_REWRITE_TAC [LET_THM] >>
 `regs 14 <> 0w` by metis_tac [w2n_eq_0,NOT_ZERO_LT_ZERO] >>
 ASM_REWRITE_TAC [FUNPOW,LET_THM] >> metis_tac []);
val fallback_init_prefix = prove(
 “!m ex regs st. vmRootResourcesCode021 m ex /\ regs 14 = 0w /\
   bareStateL3021 m regs 0x110e2w st ==>
   bareStateL3021 m ((14 =+ 64w) regs) 0x110e8w (FUNPOW Next 2 st) /\
   hostFrameL3021 st (FUNPOW Next 2 st)” ,
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`] checked_vm_root_resource_init) >>
 ASM_REWRITE_TAC [LET_THM,FUNPOW] >> metis_tac []);
val fallback_stop_fact = prove(
 “vmRootStopAfter021 64w 1w 1”,
 simp [vmRootStopAfter021_def,vmRootCapacityAt021_def]);
val fallback_shift_fact = prove(
 “!j. j <= 1 ==> w2n (vmRootCapacityAt021 64w j) = 64 * 2 ** j”,
 gen_tac >> Cases_on `j` >> simp [vmRootCapacityAt021_def] >>
 Cases_on `n` >> simp [vmRootCapacityAt021_def] >> EVAL_TAC);
val fallback_loop_prefix = prove(
 “!m ex regs st. vmRootResourcesCode021 m ex /\ regs 14 = 64w /\ regs 12 = 1w /\
   bareStateL3021 m regs 0x110e8w st ==>
   bareStateL3021 m ((14 =+ 128w) ((9 =+ 64w) regs)) 0x110f0w (FUNPOW Next 3 st) /\
   hostFrameL3021 st (FUNPOW Next 3 st)” ,
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`,`1`] checked_vm_root_resource_iterations) >>
 impl_tac >- (fs [fallback_stop_fact,fallback_shift_fact]) >>
 simp [LET_THM,EXP]);
val fallback_execution_proof = prove(
 #2 (valOf (List.find (fn (n,_) => n = "vm_root_growth_args_zero_fallback") goals)),
 rpt gen_tac >> strip_tac >>
 drule_all fallback_init_prefix >> strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,`(14 =+ 64w) regs`,`FUNPOW Next 2 st`] fallback_loop_prefix) >>
 impl_tac >- (rpt conj_tac
   >- metis_tac []
   >- simp [combinTheory.UPDATE_def]
   >- simp [combinTheory.UPDATE_def]
   >- metis_tac [fallback_init_prefix]) >>
 strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,
    `(14 =+ 128w) ((9 =+ 64w) ((14 =+ 64w) regs))`,
    `FUNPOW Next 3 (FUNPOW Next 2 st)`] checked_vm_root_realloc_call) >>
 impl_tac >- (ASM_REWRITE_TAC [vmRootReallocEntry021_def] >> metis_tac [fallback_loop_prefix,FUNPOW_ADD]) >>
 simp [LET_THM] >> strip_tac >>
 gvs [GSYM FUNPOW_ADD,bareStateL3021_def,hostFrameL3021_def,
      combinTheory.UPDATE_def,combinTheory.UPDATE_APPLY,FUN_EQ_THM,FUNPOW_SUC]);
val full_loop_prefix = prove(
 “!m ex regs st. vmRootResourcesCode021 m ex /\
   0 < w2n (regs 14) /\ w2n (regs 14) < 2 ** 60 /\
   regs 12 = n2w (w2n (regs 14) + 1) /\
   bareStateL3021 m regs 0x110e8w st ==>
   bareStateL3021 m
     ((14 =+ n2w (4 * w2n (regs 14)))
      ((9 =+ n2w (2 * w2n (regs 14))) regs))
     0x110f0w (FUNPOW Next 6 st) /\ hostFrameL3021 st (FUNPOW Next 6 st)” ,
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [`regs 14`] checked_vm_root_caller_positive_full_loop) >>
 impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
   fs [] >> Omega.OMEGA_TAC) >> strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`,`2`] checked_vm_root_resource_iterations) >>
 impl_tac >- (conj_tac >- metis_tac [] >>
   conj_tac >- metis_tac [] >>
   conj_tac >- (metis_tac []) >>
   rpt strip_tac >>
   `j = 0 \/ j = 1 \/ j = 2` by decide_tac >>
   fs [vmRootCapacityAt021_def,EXP] >> metis_tac []) >>
 simp [LET_THM,EXP]);
val full_size_shift = prove(
 “!cap:word64. w2n cap < 2 ** 60 ==>
   (n2w (2 * w2n cap):word64) << 3 = n2w (16 * w2n cap)”,
 rpt strip_tac >>
 mp_tac (Q.SPECL [`3`,`2 * w2n (cap:word64)`]
   (INST_TYPE [alpha |-> “:64”] word_lsl_n2w)) >>
 simp [dimindex_64,EXP] >>
 disch_then (fn th => REWRITE_TAC [th]) >>
 simp [MULT_ASSOC]);
val full_steps_normalize = prove(
 “!st:riscv_state. FUNPOW Next 3 (FUNPOW Next 6 (Next st)) = FUNPOW Next 10 st”,
 rpt gen_tac >>
 rewrite_tac [GSYM (EVAL “3 + (6 + 1)”),FUNPOW_ADD,
              numLib.num_CONV “1”,FUNPOW_SUC,FUNPOW]);
val full_execution_proof = prove(
 #2 (valOf (List.find (fn (n,_) => n = "vm_root_growth_args_full_count_capacity") goals)),
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`] full_init_prefix) >>
 impl_tac >- metis_tac [] >> strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,`regs`,`Next st`] full_loop_prefix) >>
 impl_tac >- metis_tac [] >> strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,
    `(14 =+ n2w (4 * w2n (regs 14))) ((9 =+ n2w (2 * w2n (regs 14))) regs)`,
    `FUNPOW Next 6 (Next st)`] checked_vm_root_realloc_call) >>
 impl_tac >- (ASM_REWRITE_TAC [vmRootReallocEntry021_def] >> metis_tac [full_loop_prefix]) >>
 simp [LET_THM] >> strip_tac >>
 gvs [full_size_shift,full_steps_normalize,GSYM FUNPOW_ADD,bareStateL3021_def,hostFrameL3021_def,
      combinTheory.UPDATE_def,combinTheory.UPDATE_APPLY,FUN_EQ_THM,FUNPOW_SUC]);

open buriL3VmRootImage021Theory;
val _ = solve "vm_root_growth_args_zero_fallback" (ACCEPT_TAC fallback_execution_proof);
val _ = solve "vm_root_growth_args_full_count_capacity" (ACCEPT_TAC full_execution_proof);
