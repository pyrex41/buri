Definition protectedInputMap021_def:
 protectedInputMap021 protect m p = if protect p then m p else NONE
End
Definition protectedKnown021_def:
 protectedKnown021 protect m <=> !p:word64 . protect p ==> ?b:word8 . m p = SOME b
End
Definition countBytesProtected021_def:
 countBytesProtected021 protect vm <=>
   !i:num . i < 8 ==> protect (vm + 104w + n2w i)
End
val goals = [
 ("raise_protected_bytes", “!sub image table m ex regs y ret st protect.
   raiseEntry021 sub image table m ex regs y ret st /\
   protectedKnown021 protect m /\
   (!p:word64 . protect p ==> ex p) /\
   countBytesProtected021 protect (regs 9) /\
   (!p:word64. protect p ==> helperLive021 ex (regs 8) p /\
      runStackLive021 ex (regs 9) (regs 8) (regs 2 - 16w) p) ==>
   let post = FUNPOW Next (if sub then 97 else 98) st in
   PC post = 0x1c500w /\
   (!p:word64. protect p ==> ?b:word8 . m p = SOME b /\ post.MEM8 p = b)”),
 ("raise_protected_callee", “!sub image table m ex regs y ret st protect.
   raiseEntry021 sub image table m ex regs y ret st /\
   protectedKnown021 protect m /\
   (!p:word64 . protect p ==> ex p) /\
   countBytesProtected021 protect (regs 9) /\
   (!p:word64. protect p ==> helperLive021 ex (regs 8) p /\
      runStackLive021 ex (regs 9) (regs 8) (regs 2 - 16w) p) ==>
   let post = FUNPOW Next (if sub then 97 else 98) st in
   let projected = protectedInputMap021 protect m in
   bareStateL3021 projected (λi. GPR (n2w i) post) 0x1c500w post /\
   GPR 1w post = 0x1f768w /\ GPR 2w post = regs 2 - 192w /\
   GPR 10w post = regs 9 /\ GPR 11w post = 0x5940aw /\
   GPR 12w post = 26w /\ GPR 13w post = 1w /\ GPR 20w post = 26w /\
   4 * signed021 (GPR 8w post) = value021 sub (regs 18) y /\
   (!i:num. i < 8 ==> projected (regs 9 + 104w + n2w i) = m (regs 9 + 104w + n2w i))”)
];
