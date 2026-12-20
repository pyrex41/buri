(* run_primitive image offsets 436..441 and 470..477. Stop at the
   low-three-bit checks on misses, before any possible header read. *)
Definition runTagsBytes021_def:
 runTagsBytes021 : (word64 # word8) list =
   [(0x1dc34w,0x93w);(0x1dc35w,0x76w);(0x1dc36w,0x36w);(0x1dc37w,0x00w);
    (0x1dc38w,0x99w);(0x1dc39w,0xcew);
    (0x1dc56w,0x13w);(0x1dc57w,0xf7w);(0x1dc58w,0x3aw);(0x1dc59w,0x00w);
    (0x1dc5aw,0xe3w);(0x1dc5bw,0x0ew);(0x1dc5cw,0x07w);(0x1dc5dw,0x6ew)]
End

Definition runTagsCode021_def:
 runTagsCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) runTagsBytes021
End

val goals = [
 ("run_tag_first", “!m ex regs st.
    runTagsCode021 m ex /\ bareStateL3021 m regs 0x1dc34w st ==>
    let tag = regs 12 && 3w in
    let post = FUNPOW Next 2 st in
    bareStateL3021 m ((13 =+ tag) regs)
      (if tag = 0w then 0x1dc56w else 0x1dc3aw) post /\ hostFrameL3021 st post”),
 ("run_tag_second", “!m ex regs st.
    runTagsCode021 m ex /\ bareStateL3021 m regs 0x1dc56w st ==>
    let tag = regs 21 && 3w in
    let post = FUNPOW Next 2 st in
    bareStateL3021 m ((14 =+ tag) regs)
      (if tag = 0w then 0x1eb56w else 0x1dc5ew) post /\ hostFrameL3021 st post”),
 ("run_tags", “!m ex regs st.
    runTagsCode021 m ex /\ bareStateL3021 m regs 0x1dc34w st ==>
    let a = regs 12 && 3w in
    let b = regs 21 && 3w in
    let post = FUNPOW Next (if a = 0w then 4 else 2) st in
    let r = (13 =+ a) regs in
    bareStateL3021 m (if a = 0w then (14 =+ b) r else r)
      (if a = 0w then (if b = 0w then 0x1eb56w else 0x1dc5ew) else 0x1dc3aw) post /\
    hostFrameL3021 st post”),
 ("run_tags_witness", “!regs. ?m ex st st'.
    runTagsCode021 m ex /\ bareStateL3021 m regs 0x1dc34w st /\ ~st.done /\
    bareStateL3021 m regs 0x1dc56w st' /\ ~st'.done”)
];
