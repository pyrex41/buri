Definition overflowRootProtect021_def:
 overflowRootProtect021 protect vm <=>
   (!p:word64 . raiseProjectionExec021 p ==> protect p) /\
   countBytesProtected021 protect vm
End

val goals = [
 ("overflow_root_entry", “!sub image table m ex regs y ret st protect.
    raiseEntry021 sub image table m ex regs y ret st /\
    raiseInstall021 raiseWithProjection021 m ex /\
    protectedKnown021 protect m /\
    (!p:word64 . protect p ==> ex p) /\
    overflowRootProtect021 protect (regs 9) /\
    (!p:word64 . protect p ==>
       helperLive021 ex (regs 8) p /\
       runStackLive021 ex (regs 9) (regs 8) (regs 2 - 16w) p) /\
    regs 2 && 15w = 0w /\
    raiseFrameLayout021 ex (regs 9) (regs 2 - 192w) /\
    readLE021 8 m (regs 9 + 104w) = SOME 0w ==>
    let post = FUNPOW Next (if sub then 112 else 113) st in
    PC post = 0x110c0w /\
    GPR 1w post = 0x1c534w /\
    GPR 2w post = regs 2 - 240w /\
    GPR 10w post = regs 9 /\
    GPR 11w post = regs 2 - 232w /\
    GPR 12w post = 26w /\
    GPR 13w post = 1w /\
    GPR 20w post = 26w /\
    readLE021 8
      (raiseFrameMem021 SOME (protectedInputMap021 protect m)
        (λi. GPR (n2w i) (FUNPOW Next (if sub then 97 else 98) st)))
      (GPR 2w post + 8w) = SOME 26w /\
    readLE021 8 (λa. SOME (post.MEM8 a)) (GPR 2w post + 8w) = SOME 26w /\
    hostFrameL3021 (FUNPOW Next (if sub then 107 else 108) st) post /\
    post.procID = (FUNPOW Next (if sub then 90 else 91) st).procID /\
    post.done = (FUNPOW Next (if sub then 90 else 91) st).done /\
    post.c_ExitCode = (FUNPOW Next (if sub then 90 else 91) st).c_ExitCode /\
    (MCSR post).mtohost = (MCSR (FUNPOW Next (if sub then 90 else 91) st)).mtohost” ),
 ("overflow_root_entry_witness", “!sub image table ret.
    LENGTH image = 8190 /\ TAKE 56 image = dispatchPrefix021 /\
    LENGTH table = 596 /\ arithmeticPrefix021 table /\ raiseSites021 image ==>
    ?m ex regs y st protect. raiseEntry021 sub image table m ex regs y ret st /\
    raiseInstall021 raiseWithProjection021 m ex /\
    protectedKnown021 protect m /\
    (!p:word64 . protect p ==> ex p) /\
    overflowRootProtect021 protect (regs 9) /\
    (!p:word64 . protect p ==>
       helperLive021 ex (regs 8) p /\
       runStackLive021 ex (regs 9) (regs 8) (regs 2 - 16w) p) /\
    regs 2 && 15w = 0w /\
    raiseFrameLayout021 ex (regs 9) (regs 2 - 192w) /\
    readLE021 8 m (regs 9 + 104w) = SOME 0w /\
    ~st.done /\
    let post = FUNPOW Next (if sub then 112 else 113) st in
      PC post = 0x110c0w /\ GPR 11w post = regs 2 - 232w /\
      GPR 12w post = 26w /\
      readLE021 8
        (λa. SOME (post.MEM8 a)) (GPR 2w post + 8w) = SOME 26w /\
      hostFrameL3021 (FUNPOW Next (if sub then 107 else 108) st) post /\
      post.procID = (FUNPOW Next (if sub then 90 else 91) st).procID /\
      post.done = (FUNPOW Next (if sub then 90 else 91) st).done /\
      post.c_ExitCode = (FUNPOW Next (if sub then 90 else 91) st).c_ExitCode /\
      (MCSR post).mtohost = (MCSR (FUNPOW Next (if sub then 90 else 91) st)).mtohost” )
];
