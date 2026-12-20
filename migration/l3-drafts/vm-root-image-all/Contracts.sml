val goals = [
 ("vm_root_image_shape_all", “LENGTH vmRootImageBytes021 = 148 /\
   TAKE 12 vmRootImageBytes021 = MAP SND vmRootFrameBytes021 /\
   TAKE 12 (DROP 12 vmRootImageBytes021) = MAP SND vmRootFieldsBytes021 /\
   TAKE 10 (DROP 24 vmRootImageBytes021) = MAP SND vmRootCapacityBytes021 /\
   TAKE 14 (DROP 34 vmRootImageBytes021) = MAP SND vmRootGrowthBytes021 /\
   TAKE 12 (DROP 48 vmRootImageBytes021) = MAP SND vmRootBytes021 /\
   TAKE 2 (DROP 60 vmRootImageBytes021) = [0x1dw;0xc5w] /\
   TAKE 16 (DROP 62 vmRootImageBytes021) = MAP SND vmRootResumeBytes021 /\
   TAKE 2 (DROP 76 vmRootImageBytes021) = [0x19w;0xcdw] /\
   TAKE 16 (DROP 78 vmRootImageBytes021) = MAP SND vmRootPublishBytes021 /\
   TAKE 12 (DROP 94 vmRootImageBytes021) = MAP SND vmRootReturnBytes021 /\
   TAKE 42 (DROP 106 vmRootImageBytes021) = MAP SND vmRootFatalBytes021”),
 ("vm_root_install_implies_all", “!m ex. vmRootInstall021 m ex ==>
   vmRootFrameCode021 m ex /\ vmRootFieldsCode021 m ex /\
   vmRootCapacityCode021 m ex /\ vmRootNullCode021 m ex /\
   vmRootCode021 m ex /\ vmRootReturnCode021 m ex /\
   vmRootGrowthCode021 m ex /\ vmRootPublishCode021 m ex /\
   vmRootFatalCode021 m ex /\ vmRootResumeCode021 m ex”),
 ("vm_root_image_witness_all", “vmRootInstall021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootFrameCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootFieldsCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootCapacityCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootNullCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootReturnCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootGrowthCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootPublishCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootFatalCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootResumeCode021 vmRootImageMem021 vmRootImageExec021”),
 ("vm_root_joint_satisfiability", “?m ex. vmRootInstall021 m ex /\
   vmRootFrameCode021 m ex /\ vmRootFieldsCode021 m ex /\
   vmRootCapacityCode021 m ex /\ vmRootNullCode021 m ex /\
   vmRootCode021 m ex /\ vmRootReturnCode021 m ex /\
   vmRootGrowthCode021 m ex /\ vmRootPublishCode021 m ex /\
   vmRootFatalCode021 m ex /\ vmRootResumeCode021 m ex” )
];
