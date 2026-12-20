(* run_primitive + 0x1cb0. SUB x8,x12,x9 then C.J +0x12.
   run_primitive + 0x16da. ADD x8,x9,x12 then C.J +0x5e8. *)
Definition runOpCalcBytes021_def:
 runOpCalcBytes021 : (word64 # word8) list =
   [(0x1f730w,0x33w);(0x1f731w,0x04w);(0x1f732w,0x96w);(0x1f733w,0x40w);
    (0x1f734w,0x09w);(0x1f735w,0xa8w);
    (0x1f15aw,0x33w);(0x1f15bw,0x84w);(0x1f15cw,0xc4w);(0x1f15dw,0x00w);
    (0x1f15ew,0xe5w);(0x1f15fw,0xa3w)]
End

Definition runOpCalcCode021_def:
 runOpCalcCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) runOpCalcBytes021
End

val goals = [
 ("run_op_calc", “!sub m ex regs st.
   runOpCalcCode021 m ex /\
   bareStateL3021 m regs (if sub then 0x1f730w else 0x1f15aw) st ==>
   let post = FUNPOW Next 2 st in
   let result = if sub then regs 12 - regs 9 else regs 9 + regs 12 in
   bareStateL3021 m ((8 =+ result) regs) 0x1f746w post /\
   hostFrameL3021 st post”),
 ("run_op_calc_witness", “!sub regs. ?m ex st.
   runOpCalcCode021 m ex /\
   bareStateL3021 m regs (if sub then 0x1f730w else 0x1f15aw) st /\ ~st.done”)
];
