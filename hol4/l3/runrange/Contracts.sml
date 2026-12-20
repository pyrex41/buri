(* run_primitive offsets 7366..7377. C.SRLI takes the top two bits
   of the wrapping sum. The branch consumes that value from x11. *)
Definition runRangeBytes021_def:
 runRangeBytes021 : (word64 # word8) list =
   [(0x1f746w,0x85w);(0x1f747w,0x45w);(0x1f748w,0xf6w);(0x1f749w,0x15w);
    (0x1f74aw,0xa2w);(0x1f74bw,0x95w);(0x1f74cw,0xf9w);(0x1f74dw,0x91w);
    (0x1f74ew,0x63w);(0x1f74fw,0x8ew);(0x1f750w,0x05w);(0x1f751w,0xb8w)]
End

Definition runRangeCode021_def:
 runRangeCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) runRangeBytes021
End

val goals = [
 ("run_range", “!m ex r st.
    runRangeCode021 m ex /\ bareStateL3021 m r 0x1f746w st ==>
    let bits = ((r 8 + 0x2000000000000000w) >>> 62) in
    let post = FUNPOW Next 5 st in
    bareStateL3021 m ((11 =+ bits) r)
      (if bits = 0w then 0x1eaeaw else 0x1f752w) post /\
    hostFrameL3021 st post”),
 ("run_range_witness", “!r. ?m ex st.
    runRangeCode021 m ex /\ bareStateL3021 m r 0x1f746w st /\ ~st.done”)
];
