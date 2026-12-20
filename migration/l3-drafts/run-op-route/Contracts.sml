(* BEQ x14,x11, C.LI x11,1, BEQ x14,x11, C.BNEZ x14.
   Destinations describe control flow only. *)
Definition runOpRouteBytes021_def:
 runOpRouteBytes021 : (word64 # word8) list =
   [(0x1f14ew,0x63w);(0x1f14fw,4w);(0x1f150w,0xb7w);(0x1f151w,0x5ew);
    (0x1f152w,0x85w);(0x1f153w,0x45w);
    (0x1f154w,0x63w);(0x1f155w,0x0ew);(0x1f156w,0xb7w);(0x1f157w,0x5cw);
    (0x1f158w,0x49w);(0x1f159w,0xefw)]
End

Definition runOpRouteCode021_def:
 runOpRouteCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) runOpRouteBytes021
End

Definition runOpRouteCount021_def:
 runOpRouteCount021 (opword:word64) =
   if opword = 2w then 1 else if opword = 1w then 3 else 4
End

Definition runOpRoutePC021_def:
 runOpRoutePC021 (opword:word64) :word64 =
   if opword = 2w then 0x1f736w else if opword = 1w then 0x1f730w
   else if opword = 0w then 0x1f15aw else 0x1f1f2w
End

val goals = [
 ("op_route", “!m ex regs st.
   runOpRouteCode021 m ex /\ bareStateL3021 m regs 0x1f14ew st /\ regs 11 = 2w ==>
   let post = FUNPOW Next (runOpRouteCount021 (regs 14)) st in
   let out = if regs 14 = 2w then regs else (11 =+ 1w) regs in
   bareStateL3021 m out (runOpRoutePC021 (regs 14)) post /\ hostFrameL3021 st post”),
 ("op_route_arithmetic", “!sub m ex regs st.
   runOpRouteCode021 m ex /\ bareStateL3021 m regs 0x1f14ew st /\ regs 11 = 2w /\
   regs 14 = (if sub then 1w else 0w) ==>
   let post = FUNPOW Next (if sub then 3 else 4) st in
   bareStateL3021 m ((11 =+ 1w) regs) (if sub then 0x1f730w else 0x1f15aw) post /\
   hostFrameL3021 st post”),
 ("op_route_witness", “!regs. regs 11 = 2w ==>
   ?m ex st. runOpRouteCode021 m ex /\ bareStateL3021 m regs 0x1f14ew st /\ ~st.done”)
];
