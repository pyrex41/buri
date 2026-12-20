(* run_primitive + 0x1352. BEQ x13,x0,+0x374. *)
Definition runIntegerBranchBytes021_def:
 runIntegerBranchBytes021 : (word64 # word8) list =
   [(0x1edd2w,0x63w);(0x1edd3w,0x8aw);(0x1edd4w,0x06w);(0x1edd5w,0x36w)]
End

Definition runIntegerBranchCode021_def:
 runIntegerBranchCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) runIntegerBranchBytes021
End

val goals = [
 ("run_integer_branch", “!m ex regs st.
   runIntegerBranchCode021 m ex /\ bareStateL3021 m regs 0x1edd2w st ==>
   bareStateL3021 m regs (if regs 13 = 0w then 0x1f146w else 0x1edd6w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("run_integer_branch_witness", “!regs. ?m ex st.
   runIntegerBranchCode021 m ex /\ bareStateL3021 m regs 0x1edd2w st /\ ~st.done”)
];
