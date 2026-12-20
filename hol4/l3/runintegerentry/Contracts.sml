Definition integerSites021_def:
 integerSites021 (image:word8 list) <=>
   EVERY (λ(p:word64,b). w2n (p - 0x1da80w) < 8190 /\
                        EL (w2n (p - 0x1da80w)) image = b)
     (runTagsBytes021 ++ runOpClassBytes021 ++ runIntegerBranchBytes021)
End

Definition integerEntry021_def:
 integerEntry021 sub image table m ex regs y ret st <=>
   arithmeticDispatch021 sub image table m ex regs y ret st /\ integerSites021 image
End

val goals = [
 ("integer_code", “!image m ex.
   helperImage021 image m ex /\ integerSites021 image ==>
   runTagsCode021 m ex /\ runOpClassCode021 m ex /\ runIntegerBranchCode021 m ex”),
 ("overflow_integer", “!sub image table m ex regs y ret st.
   integerEntry021 sub image table m ex regs y ret st ==>
   let post = FUNPOW Next 77 st in
   PC post = 0x1f146w /\ GPR 1w post = 0x1da72w /\ GPR 2w post = regs 2 - 192w /\
   GPR 8w post = regs 9 /\ GPR 9w post = regs 9 /\ GPR 10w post = regs 9 /\
   GPR 11w post = (if sub then 1w else 0w) /\ GPR 12w post = regs 18 /\
   GPR 13w post = 0w /\ GPR 14w post = (if sub then 1w else 0w) /\
   GPR 15w post = 3w /\ GPR 18w post = entry_pc021 sub + 254w /\
   GPR 19w post = regs 19 /\ GPR 20w post = 10w /\ GPR 21w post = y /\
   hostFrameL3021 (FUNPOW Next 69 st) post /\
   (?m' r. bareStateL3021 m' r 0x1f146w post /\ helperImage021 image m' ex /\
       runTable021 table m' /\ runOperands021 m' (regs 9) (regs 19) (regs 8) (regs 18) y /\
       epilogueFrame021 m' (regs 2 - 16w) (regs 8) 0x661a0w)”),
 ("integer_witness", “!sub image table ret.
   LENGTH image = 8190 /\ TAKE 56 image = dispatchPrefix021 /\
   LENGTH table = 596 /\ arithmeticPrefix021 table /\ integerSites021 image ==>
   ?m ex regs y st. integerEntry021 sub image table m ex regs y ret st /\
      regs 2 && 15w = 0w /\ ~st.done”)
];
