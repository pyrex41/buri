val _ = solve "vm_root_image_shape_all" EVAL_TAC;

val vmRootInstalledAt021 = prove(
 “!m ex i. vmRootInstall021 m ex /\ i < 148 ==>
   m (vmRootImageBase021 + n2w i) = SOME (EL i vmRootImageBytes021) /\
   ex (vmRootImageBase021 + n2w i)”,
 rw [vmRootInstall021_def]);

local
 val ss = srw_ss() ++ WORD_GROUND_ss
 fun num n = numSyntax.mk_numeral (Arbnum.fromInt n)
 fun installFacts m ex is =
   let val rootAt = Q.SPECL [m,ex] vmRootInstalledAt021
       val installed = ASSUME “vmRootInstall021 m ex”
       fun at i = CONJUNCTS (MP
                   (SIMP_RULE ss [vmRootImageBase021_def,vmRootImageBytes021_def]
                     (SPEC (num i) rootAt)) installed)
   in List.concat (List.map at is) end
 fun range a n = List.tabulate (n, fn i => a + i)
in
 val _ = solve "vm_root_install_implies_all"
  (rpt gen_tac >> strip_tac >>
   simp [vmRootFrameCode021_def,vmRootFrameBytes021_def,
         vmRootFieldsCode021_def,vmRootFieldsBytes021_def,
         vmRootCapacityCode021_def,vmRootCapacityBytes021_def,
         vmRootCode021_def,vmRootBytes021_def,
         vmRootReturnCode021_def,vmRootReturnBytes021_def,
         vmRootNullCode021_def,vmRootBranchA021_def,vmRootBranchB021_def,
         vmRootGrowthCode021_def,vmRootGrowthBytes021_def,
         vmRootPublishCode021_def,vmRootPublishBytes021_def,
         vmRootFatalCode021_def,vmRootFatalBytes021_def,
         vmRootResumeCode021_def,vmRootResumeBytes021_def] >>
   asm_simp_tac ss (installFacts `m` `ex` (range 0 148)))
end;

val _ = solve "vm_root_image_witness_all"
 (simp [vmRootInstall021_def,vmRootImageMem021_def,vmRootImageExec021_def,
        vmRootImageBase021_def,vmRootImageBytes021_def,
        vmRootFrameCode021_def,vmRootFrameBytes021_def,
        vmRootFieldsCode021_def,vmRootFieldsBytes021_def,
        vmRootCapacityCode021_def,vmRootCapacityBytes021_def,
        vmRootNullCode021_def,vmRootBranchA021_def,vmRootBranchB021_def,
        vmRootCode021_def,vmRootBytes021_def,
        vmRootReturnCode021_def,vmRootReturnBytes021_def,
        vmRootGrowthCode021_def,vmRootGrowthBytes021_def,
        vmRootPublishCode021_def,vmRootPublishBytes021_def,
        vmRootFatalCode021_def,vmRootFatalBytes021_def,
        vmRootResumeCode021_def,vmRootResumeBytes021_def] >>
  metis_tac [vmRootInstalledAt021]);

val _ = solve "vm_root_joint_satisfiability"
 (map_every qexists_tac [`vmRootImageMem021`,`vmRootImageExec021`] >>
  simp [vmRootInstall021_def,vmRootImageMem021_def,vmRootImageExec021_def,
        vmRootImageBase021_def,vmRootImageBytes021_def,
        vmRootFrameCode021_def,vmRootFrameBytes021_def,
        vmRootFieldsCode021_def,vmRootFieldsBytes021_def,
        vmRootCapacityCode021_def,vmRootCapacityBytes021_def,
        vmRootNullCode021_def,vmRootBranchA021_def,vmRootBranchB021_def,
        vmRootCode021_def,vmRootBytes021_def,
        vmRootReturnCode021_def,vmRootReturnBytes021_def,
        vmRootGrowthCode021_def,vmRootGrowthBytes021_def,
        vmRootPublishCode021_def,vmRootPublishBytes021_def,
        vmRootFatalCode021_def,vmRootFatalBytes021_def,
        vmRootResumeCode021_def,vmRootResumeBytes021_def] >>
  metis_tac [vmRootInstalledAt021]);
