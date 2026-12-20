Definition runPrefix021_def:
 runPrefix021 : word8 list =
  [0x71w;0x71w;0x06w;0xf5w;0x22w;0xf1w;0x26w;0xedw;
   0x4aw;0xe9w;0x4ew;0xe5w;0x52w;0xe1w;0xd6w;0xfcw;
   0x13w;0x06w;0x40w;0x09w]
End

Definition runTable021_def:
 runTable021 (table:word8 list) m <=>
    LENGTH table = 596 /\
    (!p:word64. w2n (p - 0x5d5a0w) < 596 ==>
       m p = SOME (EL (w2n (p - 0x5d5a0w)) table))
End

Definition runLiveEntry021_def:
 runLiveEntry021 sub image table m ex regs y ret st <=>
    bridgeEntry021 sub image m ex regs y ret st /\
    TAKE 20 image = runPrefix021 /\ runTable021 table m /\
    helperLayout021 (λp. ex p \/ w2n (p - 0x5d5a0w) < 596)
      (regs 8) (regs 9) (regs 2) /\
    runStackLayout021 ex (regs 9) (regs 8) (regs 2 - 16w)
End

val goals = [
 ("table_live", “!sub image table m ex regs y ret st.
   runLiveEntry021 sub image table m ex regs y ret st ==>
   let m' = bridgeMem021 SOME m regs y in
   runTable021 table m' /\ runStackCode021 m' ex /\ runLimitCode021 m' ex /\
   (!p. w2n (p - 0x5d5a0w) < 596 ==>
       (FUNPOW Next 49 st).MEM8 p = st.MEM8 p)”),
 ("run_frame", “!sub image table m ex regs y ret st.
   runLiveEntry021 sub image table m ex regs y ret st ==>
   let post = FUNPOW Next 58 st in
   let mid = FUNPOW Next 49 st in
   let base = regs 2 - 192w in
   let m' = bridgeMem021 SOME m regs y in
   PC post = 0x1da94w /\ GPR 1w post = 0x1da72w /\ GPR 2w post = base /\
   GPR 8w post = regs 9 /\ GPR 9w post = regs 9 /\ GPR 10w post = regs 9 /\
   GPR 11w post = (if sub then 1w else 0w) /\ GPR 12w post = 148w /\
   GPR 18w post = entry_pc021 sub + 254w /\ GPR 19w post = regs 19 /\
   (?r. bareStateL3021 m' r 0x1da80w mid /\
        let m'' = runStackMem021 SOME m' r in
        bareStateL3021 m'' ((12 =+ 148w) ((2 =+ base) r)) 0x1da94w post /\
        helperImage021 image m'' ex /\ runTable021 table m'' /\
        runStackSaved021 m'' base r /\
        epilogueFrame021 m'' (regs 2 - 16w) (regs 8) 0x661a0w /\
        (!p. runStackLive021 ex (regs 9) (regs 8) (regs 2 - 16w) p ==>
             m'' p = m' p /\ post.MEM8 p = mid.MEM8 p) /\
        post.MEM8 = runStackMem021 I mid.MEM8 r) /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("run_live_witness", “!sub image table ret.
   LENGTH image = 8190 /\ TAKE 20 image = runPrefix021 /\ LENGTH table = 596 ==>
   ?m ex regs y st. runLiveEntry021 sub image table m ex regs y ret st /\
     regs 2 && 15w = 0w /\ ~st.done”)
];
