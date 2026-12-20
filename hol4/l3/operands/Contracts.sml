(* VM fields published by the arithmetic overflow path. The two readbacks
   at offsets 56 and 64 are the original tagged operands, in source order. *)
Definition runOperands021_def:
 runOperands021 m (vm:word64) hp fp x y <=>
   readLE021 8 m vm = SOME hp /\
   readLE021 8 m (vm + 16w) = SOME fp /\
   readLE021 8 m (vm + 24w) = SOME (fp + 40w) /\
   readLE021 8 m (vm + 56w) = SOME x /\
   readLE021 8 m (vm + 64w) = SOME y
End

val goals = [
 ("bridge_operands", “!ex m regs y.
   helperLayout021 ex (regs 8) (regs 9) (regs 2) ==>
   runOperands021 (bridgeMem021 SOME m regs y)
     (regs 9) (regs 19) (regs 8) (regs 18) y”),
 (* Applies to subsequent partial memories and to a total L3 byte map
    lifted with SOME. The first 72 VM bytes suffice, including wraparound. *)
 ("operands_stable", “!m m' vm hp fp x y.
   runOperands021 m vm hp fp x y /\
   (!p b. w2n (p - vm) < 72 /\ m p = SOME b ==> m' p = SOME b) ==>
   runOperands021 m' vm hp fp x y”),
 ("run_operands", “!sub image m ex regs y ret st.
   bridgeEntry021 sub image m ex regs y ret st ==>
   let post = FUNPOW Next 49 st in
   let m' = bridgeMem021 SOME m regs y in
   PC post = 0x1da80w /\ GPR 10w post = regs 9 /\
   (?r. bareStateL3021 m' r 0x1da80w post) /\
   runOperands021 m' (GPR 10w post) (regs 19) (regs 8) (regs 18) y /\
   runOperands021 (λp. SOME (post.MEM8 p)) (GPR 10w post)
     (regs 19) (regs 8) (regs 18) y”),
 ("operands_witness", “!sub image ret. LENGTH image = 8190 ==>
   ?m ex regs y st. bridgeEntry021 sub image m ex regs y ret st /\ ~st.done /\
     runOperands021 (bridgeMem021 SOME m regs y)
       (regs 9) (regs 19) (regs 8) (regs 18) y”)
];
