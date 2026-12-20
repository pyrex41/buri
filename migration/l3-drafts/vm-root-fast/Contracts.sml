Definition vmRootFastStackDisjoint021_def:
 vmRootFastStackDisjoint021 (sp:word64) (vm:word64) (roots:word64) (cap:word64) <=>
   (!i:num . i < 336 ==> ~vmRootFrameWrite021 sp (vm + n2w i)) /\
   (!i:num . i < 8 * w2n cap ==> ~vmRootFrameWrite021 sp (roots + n2w i))
End

val goals = [
 ("vm_root_fast_branch", “!m ex regs st vm count capacity roots.
    vmRootInstall021 m ex /\ vmRootFrameLayout021 ex (regs 2) /\
    vmRootFieldsLayout021 vm /\ vmRootPrefixFieldsOutsideFrame021 (regs 2) vm /\
    regs 10 = vm /\ readLE021 8 m (vm + 0x140w) = SOME count /\
    readLE021 8 m (vm + 0x148w) = SOME capacity /\
    readLE021 8 m (vm + 0x138w) = SOME roots /\
    bareStateL3021 m regs 0x110c0w st ==>
    let prefix = FUNPOW Next 12 st in
    let base = vmRootFrameBase021 (regs 2) in
    let r0 = (2 =+ base) regs in
    let r1 = (8 =+ vm) r0 in
    let r2 = (13 =+ count) r1 in
    let r3 = (14 =+ capacity) r2 in
    let r4 = (10 =+ roots) r3 in
    let r5 = (12 =+ count + 1w) r4 in
    let r6 = (18 =+ regs 11) r5 in
    bareStateL3021 (vmRootFrameMem021 SOME m regs) r6
      (if capacity >=+ (count + 1w) then 0x1110cw else 0x110e2w) prefix”),
 ("vm_root_fast_24", “!m ex regs st vm count capacity roots ra s0 s1 s2.
    vmRootInstall021 m ex /\ vmRootFrameLayout021 ex (regs 2) /\
    vmRootFieldsLayout021 vm /\ vmRootPrefixFieldsOutsideFrame021 (regs 2) vm /\
    vmRootFastStackDisjoint021 (regs 2) vm roots capacity /\
    w2n (regs 2) >= 32 /\ w2n count + 1 < 2 ** 64 /\
    0x1111e <= w2n vm /\ 0x1111e <= w2n roots /\
    roots && 7w = 0w /\ regs 11 <> 0w /\
    w2n vm + 0x150 < 2 ** 64 /\
    w2n roots + 8 * w2n capacity < 2 ** 64 /\
    (w2n vm + 0x150 <= w2n roots \/
     w2n roots + 8 * w2n capacity <= w2n vm) /\
    (w2n roots >= 0x11154 \/ w2n roots + 8 * w2n capacity <= 0x110c0) /\
    readLE021 8 m (vm + 0x140w) = SOME count /\
    readLE021 8 m (vm + 0x148w) = SOME capacity /\
    readLE021 8 m (vm + 0x138w) = SOME roots /\
    regs 10 = vm /\ regs 1 = ra /\ regs 8 = s0 /\ regs 9 = s1 /\
    regs 18 = s2 /\ roots <> 0w /\ capacity >=+ (count + 1w) /\
    bareStateL3021 m regs 0x110c0w st ==>
    let base = vmRootFrameBase021 (regs 2) in
    let p0 = (2 =+ base) regs in
    let p1 = (8 =+ vm) p0 in
    let p2 = (13 =+ count) p1 in
    let p3 = (14 =+ capacity) p2 in
    let p4 = (10 =+ roots) p3 in
    let p5 = (12 =+ count + 1w) p4 in
    let prefRegs = (18 =+ regs 11) p5 in
    let post = FUNPOW Next 24 st in
    let publishMem = vmRootPublishMap021 (vmRootFrameMem021 SOME m regs) prefRegs in
    let scaledRegs = (13 =+ (count << 3)) prefRegs in
    let publishRegs = (10 =+ (roots + (count << 3))) scaledRegs in
    let returnedRegs = (2 =+ base + 32w)
       ((18 =+ s2) ((9 =+ s1) ((8 =+ s0) ((1 =+ ra) publishRegs)))) in
    bareStateL3021 publishMem returnedRegs (ra && ~~~1w) post /\
    post.MEM8 = storeLE021 I
       (storeLE021 I
        (storeLE021 I (vmRootFrameMem021 I st.MEM8 regs)
          (vm + 0x138w) roots)
        (vm + 0x140w) (count + 1w))
       (roots + (count << 3)) (regs 11) /\
    vmRootHostFrame021 st post /\
    readLE021 8 publishMem (vm + 0x138w) = SOME roots /\
    readLE021 8 publishMem (vm + 0x140w) = SOME (count + 1w) /\
    readLE021 8 publishMem (vm + 0x148w) = SOME capacity /\
    readLE021 8 publishMem (roots + (count << 3)) = SOME (regs 11) /\
    (!i:num . i < w2n count ==>
      readLE021 8 publishMem (roots + n2w (8 * i)) =
      readLE021 8 (vmRootFrameMem021 SOME m regs) (roots + n2w (8 * i))) /\
    GPR 1w post = ra /\ GPR 2w post = regs 2 /\
    GPR 8w post = s0 /\ GPR 9w post = s1 /\ GPR 18w post = s2”),
 ("vm_root_fast_full_witness", “?m ex regs st.
    m = (let mem0 = vmRootImageMem021 in
         let mem1 = storeLE021 SOME mem0 0x20140w 4w in
         let mem2 = storeLE021 SOME mem1 0x20148w 8w in
         let mem3 = storeLE021 SOME mem2 0x20138w 0x30000w in
         let mem4 = storeLE021 SOME mem3 0x30000w 0x100w in
         let mem5 = storeLE021 SOME mem4 0x30008w 0x101w in
         let mem6 = storeLE021 SOME mem5 0x30010w 0x102w in
         storeLE021 SOME mem6 0x30018w 0x103w) /\
    ex = vmRootImageExec021 /\
    regs = (let r0 = (1 =+ 0x2222w) (λr:num. 0w:word64) in
           let r1 = (10 =+ 0x20000w) r0 in
           let r2 = (2 =+ 0x8000w) r1 in
           let r3 = (8 =+ 0x8888w) r2 in
           let r4 = (9 =+ 0x9999w) r3 in
           let r5 = (11 =+ 0x1234w) r4 in
           (18 =+ 0x1234w) r5) /\
    vmRootInstall021 m ex /\ bareStateL3021 m regs 0x110c0w st /\ ~st.done /\
    vmRootFrameLayout021 ex (regs 2) /\ vmRootFieldsLayout021 (regs 10) /\
    vmRootPrefixFieldsOutsideFrame021 (regs 2) (regs 10) /\
    vmRootFastStackDisjoint021 (regs 2) (regs 10) (0x30000w:word64) (8w:word64) /\
    w2n (regs 10) + 0x150 < 2 ** 64 /\
    w2n (0x30000w:word64) + 8 * w2n (8w:word64) < 2 ** 64 /\
    (w2n (regs 10) + 0x150 <= w2n (0x30000w:word64) \/
     w2n (0x30000w:word64) + 8 * w2n (8w:word64) <= w2n (regs 10)) /\
    (w2n (0x30000w:word64) >= 0x11154 \/
     w2n (0x30000w:word64) + 8 * w2n (8w:word64) <= 0x110c0) /\
    regs 11 <> 0w /\ (0x30000w:word64) && 7w = 0w /\
    readLE021 8 m 0x20140w = SOME 4w /\
    readLE021 8 m 0x20148w = SOME 8w /\
    readLE021 8 m 0x20138w = SOME 0x30000w /\
    !i:num . i < 4 ==> readLE021 8 m (0x30000w + n2w (8 * i)) = SOME (n2w (0x100 + i))”)
];
