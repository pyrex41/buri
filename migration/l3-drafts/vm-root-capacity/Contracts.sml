(* Locked vm_root bytes at 0x110d8 through the BGEU at 0x110de. *)
Definition vmRootCapacityBytes021_def:
 vmRootCapacityBytes021 : (word64 # word8) list =
   [(0x110d8w,0x13w);(0x110d9w,0x86w);(0x110daw,0x16w);(0x110dbw,0x00w);
    (0x110dcw,0x2ew);(0x110ddw,0x89w);
    (0x110dew,0x63w);(0x110dfw,0x77w);(0x110e0w,0xc7w);(0x110e1w,0x02w)]
End

Definition vmRootCapacityCode021_def:
 vmRootCapacityCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootCapacityBytes021
End

val goals = [
 ("vm_root_capacity", “!m ex regs st.
    vmRootCapacityCode021 m ex /\ bareStateL3021 m regs 0x110d8w st ==>
    let count1 = regs 13 + 1w in
    let post = FUNPOW Next 3 st in
    bareStateL3021 m ((18 =+ regs 11) ((12 =+ count1) regs))
      (if regs 14 >=+ count1 then 0x1110cw else 0x110e2w) post /\
    hostFrameL3021 st post”),
 ("vm_root_capacity_witness", “!count capacity:word64. ?regs m ex st.
    regs 13 = count /\ regs 14 = capacity /\
    vmRootCapacityCode021 m ex /\ bareStateL3021 m regs 0x110d8w st /\ ~st.done”),
 ("vm_root_capacity_unsigned_witness", “?regs m ex st.
    regs 13 = 0w /\ regs 14 = 0x8000000000000000w /\
    vmRootCapacityCode021 m ex /\ bareStateL3021 m regs 0x110d8w st /\
    regs 14 >=+ (regs 13 + 1w) /\ ~(regs 14 >= (regs 13 + 1w)) /\ ~st.done” )
];
