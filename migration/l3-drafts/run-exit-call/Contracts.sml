(* Exact run_primitive bytes at 0x1f760 and 0x1f764, before callee fetch. *)
Definition runExitCallBytes021_def:
 runExitCallBytes021 : (word64 # word8) list =
   [(0x1f760w,0x97w);(0x1f761w,0xd0w);(0x1f762w,0xffw);(0x1f763w,0xffw);
    (0x1f764w,0xe7w);(0x1f765w,0x80w);(0x1f766w,0x00w);(0x1f767w,0xdaw)]
End

Definition runExitCallCode021_def:
 runExitCallCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) runExitCallBytes021
End

val goals = [
 ("run_exit_call", “!m ex regs st.
    runExitCallCode021 m ex /\ bareStateL3021 m regs 0x1f760w st ==>
    let auipc = Next st in
    let post = Next auipc in
    bareStateL3021 m ((1 =+ 0x1f768w) regs) 0x1c500w post /\
    hostFrameL3021 st post”),
 ("run_exit_call_witness", “!regs. ?m ex st.
    runExitCallCode021 m ex /\ bareStateL3021 m regs 0x1f760w st /\ ~st.done”)
];
