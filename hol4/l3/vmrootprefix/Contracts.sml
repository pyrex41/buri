Definition vmRootPrefixExec021_def:
 vmRootPrefixExec021 (p:word64) <=> 0x110c0 <= w2n p /\ w2n p < 0x110e2
End

Definition vmRootPrefixFieldsOutsideFrame021_def:
 vmRootPrefixFieldsOutsideFrame021 (sp:word64) (vm:word64) <=>
   !i:num . i < 8 ==>
     ~vmRootFrameWrite021 sp (vm + 0x138w + n2w i) /\
     ~vmRootFrameWrite021 sp (vm + 0x140w + n2w i) /\
     ~vmRootFrameWrite021 sp (vm + 0x148w + n2w i)
End

val goals = [
 ("vm_root_prefix", “!m ex regs st vm root13 root14 root10.
    vmRootFrameCode021 m ex /\ vmRootFrameLayout021 ex (regs 2) /\
    vmRootFieldsCode021 m ex /\ vmRootFieldsLayout021 vm /\
    vmRootPrefixFieldsOutsideFrame021 (regs 2) vm /\
    readLE021 8 m (vm + 0x140w) = SOME root13 /\
    readLE021 8 m (vm + 0x148w) = SOME root14 /\
    readLE021 8 m (vm + 0x138w) = SOME root10 /\
    vmRootCapacityCode021 m ex /\ regs 10 = vm /\
    bareStateL3021 m regs 0x110c0w st ==>
    let base = vmRootFrameBase021 (regs 2) in
    let frameRegs = (8 =+ regs 10) ((2 =+ base) regs) in
    let fieldsRegs13 = (13 =+ root13) frameRegs in
    let fieldsRegs14 = (14 =+ root14) fieldsRegs13 in
    let fieldsRegs = (10 =+ root10) fieldsRegs14 in
    let finalRegs = (18 =+ regs 11) ((12 =+ root13 + 1w) fieldsRegs) in
    let post = FUNPOW Next 12 st in
    bareStateL3021 (vmRootFrameMem021 SOME m regs) finalRegs
      (if root14 >=+ (root13 + 1w) then 0x1110cw else 0x110e2w) post /\
    post.MEM8 = vmRootFrameMem021 I st.MEM8 regs /\
    post.procID = st.procID /\ post.done = st.done /\
    post.c_ExitCode = st.c_ExitCode /\
    (MCSR post).mtohost = (MCSR st).mtohost /\
    readLE021 8 (vmRootFrameMem021 SOME m regs) (vm + 0x138w) = SOME root10 /\
    readLE021 8 (vmRootFrameMem021 SOME m regs) (vm + 0x140w) = SOME root13 /\
    readLE021 8 (vmRootFrameMem021 SOME m regs) (vm + 0x148w) = SOME root14”),
 ("vm_root_prefix_count_lt_capacity_witness", “?regs m ex st.
    ex = vmRootPrefixExec021 /\ regs 10 = 0x4000w /\ regs 2 = 0x8000w /\
    regs 11 = 0x5200w /\
    vmRootFrameCode021 m ex /\ vmRootFrameLayout021 ex (regs 2) /\
    vmRootFieldsCode021 m ex /\ vmRootFieldsLayout021 (regs 10) /\
    vmRootPrefixFieldsOutsideFrame021 (regs 2) (regs 10) /\
    readLE021 8 m (regs 10 + 0x140w) = SOME 2w /\
    readLE021 8 m (regs 10 + 0x148w) = SOME 3w /\
    readLE021 8 m (regs 10 + 0x138w) = SOME 0x5000w /\
    readLE021 8 m 0x5000w = SOME 0x4100w /\
    readLE021 8 m 0x5008w = SOME 0x4200w /\
    vmRootCapacityCode021 m ex /\ bareStateL3021 m regs 0x110c0w st /\ ~st.done”),
 ("vm_root_prefix_count_eq_capacity_witness", “?regs m ex st.
    ex = vmRootPrefixExec021 /\ regs 10 = 0x4000w /\ regs 2 = 0x8000w /\
    regs 11 = 0x5200w /\
    vmRootFrameCode021 m ex /\ vmRootFrameLayout021 ex (regs 2) /\
    vmRootFieldsCode021 m ex /\ vmRootFieldsLayout021 (regs 10) /\
    vmRootPrefixFieldsOutsideFrame021 (regs 2) (regs 10) /\
    readLE021 8 m (regs 10 + 0x140w) = SOME 3w /\
    readLE021 8 m (regs 10 + 0x148w) = SOME 3w /\
    readLE021 8 m (regs 10 + 0x138w) = SOME 0x5000w /\
    readLE021 8 m 0x5000w = SOME 0x4100w /\
    readLE021 8 m 0x5008w = SOME 0x4200w /\
    readLE021 8 m 0x5010w = SOME 0x4300w /\
    vmRootCapacityCode021 m ex /\ bareStateL3021 m regs 0x110c0w st /\ ~st.done”)
];
