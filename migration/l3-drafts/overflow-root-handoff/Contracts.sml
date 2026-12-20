Definition overflowRootHandoffProtected021_def:
 overflowRootHandoffProtected021 protect vm <=>
   overflowRootProtect021 protect vm /\
   (!p:word64 . vmRootImageExec021 p ==> protect p) /\
   (!i:num . i < 24 ==> protect (vm + 0x138w + n2w i))
End

Definition overflowRootHandoffRoots021_def:
 overflowRootHandoffRoots021 vm roots capacity count sp <=>
   vmRootFieldsLayout021 vm /\ vmRootFrameLayout021 vmRootImageExec021 sp /\
   vmRootPrefixFieldsOutsideFrame021 sp vm /\
   vmRootFastStackDisjoint021 sp vm roots capacity /\
   w2n sp >= 32 /\
   0x1111e <= w2n vm /\ 0x1111e <= w2n roots /\
   w2n count + 1 < 2 ** 64 /\ capacity >=+ (count + 1w) /\
   roots <> 0w /\ roots && 7w = 0w /\
   w2n vm + 0x150 < 2 ** 64 /\
   w2n roots + 8 * w2n capacity < 2 ** 64 /\
   (w2n vm + 0x150 <= w2n roots \/ w2n roots + 8 * w2n capacity <= w2n vm) /\
   (w2n roots >= 0x11154 \/ w2n roots + 8 * w2n capacity <= 0x110c0)
End

val goals = [
 ("overflow_root_handoff", “!sub image table m ex regs y ret st protect count capacity roots.
    raiseEntry021 sub image table m ex regs y ret st /\
    raiseInstall021 raiseWithProjection021 m ex /\
    vmRootInstall021 m ex /\
    protectedKnown021 protect m /\
    (!p:word64 . protect p ==> ex p) /\
    overflowRootHandoffProtected021 protect (regs 9) /\
    (!p:word64 . protect p ==>
       helperLive021 ex (regs 8) p /\
       runStackLive021 ex (regs 9) (regs 8) (regs 2 - 16w) p) /\
    w2n (regs 2) >= 272 /\
    regs 2 && 15w = 0w /\
    raiseFrameLayout021 ex (regs 9) (regs 2 - 192w) /\
    readLE021 8 m (regs 9 + 104w) = SOME 0w /\
    readLE021 8 m (regs 9 + 0x140w) = SOME count /\
    readLE021 8 m (regs 9 + 0x148w) = SOME capacity /\
    readLE021 8 m (regs 9 + 0x138w) = SOME roots /\
    overflowRootHandoffRoots021 (regs 9) roots capacity count (regs 2 - 240w) ==>
    let post = FUNPOW Next (if sub then 112 else 113) st in
    let handoffMem = (λa. SOME (post.MEM8 a)) in
    let handoffRegs = (λi. GPR (n2w i) post) in
    bareStateL3021 handoffMem handoffRegs 0x110c0w post /\
    vmRootInstall021 handoffMem ex /\
    readLE021 8 handoffMem (regs 9 + 0x140w) = SOME count /\
    readLE021 8 handoffMem (regs 9 + 0x148w) = SOME capacity /\
    readLE021 8 handoffMem (regs 9 + 0x138w) = SOME roots /\
    GPR 1w post = 0x1c534w /\
    GPR 2w post = regs 2 - 240w /\
    GPR 10w post = regs 9 /\
    GPR 11w post = GPR 2w post + 8w /\
    GPR 12w post = 26w /\
    readLE021 8 handoffMem (GPR 2w post + 8w) = SOME 26w /\
    hostFrameL3021 (FUNPOW Next (if sub then 107 else 108) st) post /\
    post.procID = (FUNPOW Next (if sub then 90 else 91) st).procID /\
    post.done = (FUNPOW Next (if sub then 90 else 91) st).done /\
    post.c_ExitCode = (FUNPOW Next (if sub then 90 else 91) st).c_ExitCode /\
    (MCSR post).mtohost = (MCSR (FUNPOW Next (if sub then 90 else 91) st)).mtohost /\
    post.MEM8 (GPR 2w post + 8w) = 26w” ),
 ("overflow_root_handoff_witness", “!sub image table ret.
    LENGTH image = 8190 /\ TAKE 56 image = dispatchPrefix021 /\
    LENGTH table = 596 /\ arithmeticPrefix021 table /\ raiseSites021 image ==>
    ?m ex regs y st protect count capacity roots.
      raiseEntry021 sub image table m ex regs y ret st /\
      raiseInstall021 raiseWithProjection021 m ex /\ vmRootInstall021 m ex /\
      protectedKnown021 protect m /\ (!p:word64 . protect p ==> ex p) /\
      overflowRootHandoffProtected021 protect (regs 9) /\
      (!p:word64 . protect p ==>
        helperLive021 ex (regs 8) p /\
        runStackLive021 ex (regs 9) (regs 8) (regs 2 - 16w) p) /\
      w2n (regs 2) >= 272 /\
      regs 2 && 15w = 0w /\ raiseFrameLayout021 ex (regs 9) (regs 2 - 192w) /\
      readLE021 8 m (regs 9 + 104w) = SOME 0w /\
      readLE021 8 m (regs 9 + 0x140w) = SOME count /\
      readLE021 8 m (regs 9 + 0x148w) = SOME capacity /\
      readLE021 8 m (regs 9 + 0x138w) = SOME roots /\
      overflowRootHandoffRoots021 (regs 9) roots capacity count (regs 2 - 240w) /\
      ~st.done /\
      let post = FUNPOW Next (if sub then 112 else 113) st in
      let handoffMem = (λa. SOME (post.MEM8 a)) in
      bareStateL3021 handoffMem (λi. GPR (n2w i) post) 0x110c0w post /\
      vmRootInstall021 handoffMem ex /\
      readLE021 8 handoffMem (regs 9 + 0x140w) = SOME count /\
      readLE021 8 handoffMem (regs 9 + 0x148w) = SOME capacity /\
      readLE021 8 handoffMem (regs 9 + 0x138w) = SOME roots /\
      GPR 1w post = 0x1c534w /\ GPR 2w post = regs 2 - 240w /\
      GPR 10w post = regs 9 /\ GPR 11w post = GPR 2w post + 8w /\
      GPR 12w post = 26w /\
      readLE021 8 handoffMem (GPR 2w post + 8w) = SOME 26w /\
      hostFrameL3021 (FUNPOW Next (if sub then 107 else 108) st) post /\
      post.procID = (FUNPOW Next (if sub then 90 else 91) st).procID /\
      post.done = (FUNPOW Next (if sub then 90 else 91) st).done /\
      post.c_ExitCode = (FUNPOW Next (if sub then 90 else 91) st).c_ExitCode /\
      (MCSR post).mtohost = (MCSR (FUNPOW Next (if sub then 90 else 91) st)).mtohost” )
];
