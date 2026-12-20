(* Exact bytes for raise_with+0x14..+0x28, from locked v0.21 ELF. *)
Definition raiseQuietBytes021_def:
 raiseQuietBytes021 : (word64 # word8) list =
   [(0x1c514w,0x11w);(0x1c515w,0xc9w);
    (0x1c516w,0x2cw);(0x1c517w,0x70w);
    (0x1c518w,0x12w);(0x1c519w,0x05w);
    (0x1c51aw,0x2ew);(0x1c51bw,0x95w);
    (0x1c51cw,0x03w);(0x1c51dw,0x45w);
    (0x1c51ew,0x05w);(0x1c51fw,0xffw);
    (0x1c520w,0x93w);(0x1c521w,0x75w);
    (0x1c522w,0x15w);(0x1c523w,0x00w);
    (0x1c524w,0x09w);(0x1c525w,0x45w);
    (0x1c526w,0xe5w);(0x1c527w,0xe1w)]
End

Definition raiseQuietCode021_def:
 raiseQuietCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) raiseQuietBytes021
End

Definition raiseQuietHandlerAddress021_def:
 raiseQuietHandlerAddress021 handlers count = handlers + (count << 4) - 16w
End

val goals = [
 ("raise_quiet_empty", “!m ex regs st vm.
    raiseQuietCode021 m ex /\
    regs 10 = 0w /\ regs 8 = vm /\
    bareStateL3021 m regs 0x1c514w st ==>
    let post = FUNPOW Next 1 st in
    bareStateL3021 m regs 0x1c528w post /\
    hostFrameL3021 st post /\
    (!p. post.MEM8 p = st.MEM8 p)” ),
 ("raise_quiet_nonempty", “!m ex regs st vm handlers fpbyte.
    raiseQuietCode021 m ex /\
    regs 10 <> 0w /\ regs 8 = vm /\
    (vm + 0x60w) && 7w = 0w /\
    w2n vm + 96 < 2 ** 64 /\
    16 <= w2n handlers + 16 * w2n (regs 10) /\
    w2n handlers + 16 * w2n (regs 10) < 2 ** 64 /\
    (w2n (vm + 0x60w) + 8 <= 0x1c514 \/ 0x1c528 <= w2n (vm + 0x60w)) /\
    readLE021 8 m (vm + 0x60w) = SOME handlers /\
    (w2n (handlers + (regs 10 * 16w) - 16w) + 1 <= 0x1c514 \/
      0x1c528 <= w2n (handlers + (regs 10 * 16w) - 16w)) /\
    readLE021 1 m (handlers + (regs 10 * 16w) - 16w) = SOME fpbyte /\
    bareStateL3021 m regs 0x1c514w st ==>
    let post = FUNPOW Next 8 st in
    (if fpbyte && 1w = 1w then
       bareStateL3021 m
        ((11 =+ 1w) ((10 =+ 2w) regs)) 0x1c606w post
     else
       bareStateL3021 m
        ((11 =+ 0w) ((10 =+ 2w) regs)) 0x1c528w post) /\
    hostFrameL3021 st post /\
    (!p. post.MEM8 p = st.MEM8 p)” ),
 ("raise_quiet_empty_witness", “!vm.
    ?regs m ex st.
      regs 8 = vm /\ regs 10 = 0w /\ raiseQuietCode021 m ex /\
      bareStateL3021 m regs 0x1c514w st /\ ~st.done” ),
 ("raise_quiet_nonempty_witness", “!fpbyte:word64. w2n fpbyte < 256 ==>
    ?regs vm handlers m ex st.
      regs 8 = vm /\ regs 10 <> 0w /\
      (vm + 0x60w) && 7w = 0w /\
      w2n vm + 96 < 2 ** 64 /\
      16 <= w2n handlers + 16 * w2n (regs 10) /\
      w2n handlers + 16 * w2n (regs 10) < 2 ** 64 /\
      (w2n (vm + 0x60w) + 8 <= 0x1c514 \/
        0x1c528 <= w2n (vm + 0x60w)) /\
      (w2n (handlers + (regs 10 * 16w) - 16w) + 1 <= 0x1c514 \/
        0x1c528 <= w2n (handlers + (regs 10 * 16w) - 16w)) /\
      readLE021 8 m (vm + 0x60w) = SOME handlers /\
      readLE021 1 m (handlers + (regs 10 * 16w) - 16w) = SOME fpbyte /\
      raiseQuietCode021 m ex /\
      bareStateL3021 m regs 0x1c514w st /\ ~st.done” )
];
