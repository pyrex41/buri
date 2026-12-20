Definition raiseSites021_def:
 raiseSites021 (image:word8 list) <=>
   exitSites021 image /\
   EVERY (λ(p:word64,b). w2n (p - 0x1da80w) < 8190 /\
                        EL (w2n (p - 0x1da80w)) image = b)
     (runExitSetupBytes ++ runExitCallBytes021)
End

Definition overflowText021_def:
 overflowText021 : word8 list =
    [0x69w;0x6ew;0x74w;0x65w;0x67w;0x65w;0x72w;0x20w;
     0x6fw;0x76w;0x65w;0x72w;0x66w;0x6cw;0x6fw;0x77w;0w]
End

Definition messageImage021_def:
 messageImage021 m ex <=>
   !p:word64. w2n (p - 0x5940aw) < 17 ==>
     m p = SOME (EL (w2n (p - 0x5940aw)) overflowText021) /\ ex p
End

Definition raiseEntry021_def:
 raiseEntry021 sub image table m ex regs y ret st <=>
   arithmeticDispatch021 sub image table m ex regs y ret st /\
   raiseSites021 image /\ messageImage021 m ex
End

val goals = [
 ("raise_code", “!image m ex.
   helperImage021 image m ex /\ raiseSites021 image ==>
   runExitSetupCode m ex /\ runExitCallCode021 m ex”),
 ("raise_message", “!sub image table m ex regs y ret st.
   raiseEntry021 sub image table m ex regs y ret st ==>
   !p:word64. w2n (p - 0x5940aw) < 17 ==>
    st.MEM8 p = EL (w2n (p - 0x5940aw)) overflowText021 /\
    (FUNPOW Next 58 st).MEM8 p = st.MEM8 p /\
    (FUNPOW Next 77 st).MEM8 p = st.MEM8 p /\
    (FUNPOW Next (if sub then 90 else 91) st).MEM8 p = st.MEM8 p”),
 ("overflow_raise", “!sub image table m ex regs y ret st.
   raiseEntry021 sub image table m ex regs y ret st ==>
   let post = FUNPOW Next (if sub then 97 else 98) st in
   PC post = 0x1c500w /\ GPR 1w post = 0x1f768w /\ GPR 2w post = regs 2 - 192w /\
   GPR 10w post = regs 9 /\ GPR 11w post = 0x5940aw /\ GPR 12w post = 26w /\
   GPR 13w post = 1w /\ GPR 20w post = 26w /\
   4 * signed021 (GPR 8w post) = value021 sub (regs 18) y /\
   (!p:word64. w2n (p - 0x5940aw) < 17 ==>
      post.MEM8 p = EL (w2n (p - 0x5940aw)) overflowText021) /\
   hostFrameL3021 (FUNPOW Next (if sub then 90 else 91) st) post /\
   (?m' r. bareStateL3021 m' r 0x1c500w post /\ helperImage021 image m' ex /\
       runTable021 table m' /\ runOperands021 m' (regs 9) (regs 19) (regs 8) (regs 18) y /\
       epilogueFrame021 m' (regs 2 - 16w) (regs 8) 0x661a0w)”),
 ("raise_witness", “!sub image table ret.
   LENGTH image = 8190 /\ TAKE 56 image = dispatchPrefix021 /\
   LENGTH table = 596 /\ arithmeticPrefix021 table /\ raiseSites021 image ==>
   ?m ex regs y st. raiseEntry021 sub image table m ex regs y ret st /\
      regs 2 && 15w = 0w /\ ~st.done”)
];
