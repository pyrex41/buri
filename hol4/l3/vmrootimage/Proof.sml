val _ = solve "vm_root_image_shape" EVAL_TAC;

val vmRootInstalledAt021 = prove(
 “!m ex i. vmRootInstall021 m ex /\ i < 148 ==>
   m (vmRootImageBase021 + n2w i) = SOME (EL i vmRootImageBytes021) /\
   ex (vmRootImageBase021 + n2w i)”,
 rw [vmRootInstall021_def]);

local
 val ss = srw_ss() ++ WORD_GROUND_ss
 fun num n = numSyntax.mk_numeral (Arbnum.fromInt n)
 fun installFacts m ex =
   let val rootAt = Q.SPECL [m,ex] vmRootInstalledAt021
       fun at i = SIMP_RULE ss [vmRootImageBase021_def,vmRootImageBytes021_def]
                   (SPEC (num i) rootAt)
   in List.map at (List.tabulate (34, I) @ List.tabulate (14, fn n => n + 48) @
       [60,61,76,77] @ List.tabulate (12, fn n => n + 94)) end
in
 val _ = solve "vm_root_install_implies_six"
  (rpt gen_tac >> strip_tac >>
   simp [vmRootFrameCode021_def,vmRootFrameBytes021_def,
         vmRootFieldsCode021_def,vmRootFieldsBytes021_def,
         vmRootCapacityCode021_def,vmRootCapacityBytes021_def,
         vmRootCode021_def,vmRootBytes021_def,
         vmRootReturnCode021_def,vmRootReturnBytes021_def,
         vmRootNullCode021_def,vmRootBranchA021_def,vmRootBranchB021_def] >>
   metis_tac (installFacts `m` `ex`))
end;

val _ = solve "vm_root_image_witness"
 (simp [vmRootInstall021_def,vmRootImageMem021_def,vmRootImageExec021_def,
        vmRootImageBase021_def,vmRootImageBytes021_def,
        vmRootFrameCode021_def,vmRootFrameBytes021_def,
        vmRootFieldsCode021_def,vmRootFieldsBytes021_def,
        vmRootCapacityCode021_def,vmRootCapacityBytes021_def,
        vmRootNullCode021_def,vmRootBranchA021_def,vmRootBranchB021_def,
        vmRootCode021_def,vmRootBytes021_def,
        vmRootReturnCode021_def,vmRootReturnBytes021_def] >>
  metis_tac [vmRootInstalledAt021]);
