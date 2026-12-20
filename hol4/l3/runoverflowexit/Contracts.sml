Definition exitSites021_def:
 exitSites021 (image:word8 list) <=>
   integerSites021 image /\
   EVERY (λ(p:word64,b). w2n (p - 0x1da80w) < 8190 /\
                        EL (w2n (p - 0x1da80w)) image = b)
     (runUntagBytes021 ++ runOpRouteBytes021 ++ runOpCalcBytes021 ++ runRangeBytes021)
End

Definition overflowExitEntry021_def:
 overflowExitEntry021 sub image table m ex regs y ret st <=>
   arithmeticDispatch021 sub image table m ex regs y ret st /\ exitSites021 image
End

val goals = [
 ("exit_code", “!image m ex.
   helperImage021 image m ex /\ exitSites021 image ==>
   runUntagCode021 m ex /\ runOpRouteCode021 m ex /\
   runOpCalcCode021 m ex /\ runRangeCode021 m ex”),
 ("integer_result", “!sub m ex r st.
   runUntagCode021 m ex /\ runOpRouteCode021 m ex /\
   runOpCalcCode021 m ex /\ runRangeCode021 m ex /\
   bareStateL3021 m r 0x1f146w st /\ r 14 = (if sub then 1w else 0w) ==>
   let post = FUNPOW Next (if sub then 13 else 14) st in
   let z = runValue021 sub (r 12) (r 21) in
   let bits = (z + 0x2000000000000000w) >>> 62 in
   bareStateL3021 m ((11 =+ bits) ((8 =+ z) ((11 =+ 1w) (runUntagRegs021 r))))
      (if runFits021 z then 0x1eaeaw else 0x1f752w) post /\ hostFrameL3021 st post”),
 ("overflow_exit", “!sub image table m ex regs y ret st.
   overflowExitEntry021 sub image table m ex regs y ret st ==>
   let post = FUNPOW Next (if sub then 90 else 91) st in
   let z = GPR 8w post in
   PC post = 0x1f752w /\ GPR 1w post = 0x1da72w /\ GPR 2w post = regs 2 - 192w /\
   z = runValue021 sub (regs 18) y /\ 4 * signed021 z = value021 sub (regs 18) y /\
   ~runFits021 z /\ ~(GPR 11w post = 0w) /\
   GPR 12w post = word_asr (regs 18) 2 /\ GPR 9w post = word_asr y 2 /\
   GPR 10w post = regs 9 /\ GPR 21w post = y /\ hostFrameL3021 (FUNPOW Next 77 st) post /\
   (?m' r. bareStateL3021 m' r 0x1f752w post /\ helperImage021 image m' ex /\
       runTable021 table m' /\ runOperands021 m' (regs 9) (regs 19) (regs 8) (regs 18) y /\
       epilogueFrame021 m' (regs 2 - 16w) (regs 8) 0x661a0w)”),
 ("exit_witness", “!sub image table ret.
   LENGTH image = 8190 /\ TAKE 56 image = dispatchPrefix021 /\
   LENGTH table = 596 /\ arithmeticPrefix021 table /\ exitSites021 image ==>
   ?m ex regs y st. overflowExitEntry021 sub image table m ex regs y ret st /\
      regs 2 && 15w = 0w /\ ~st.done”)
];
