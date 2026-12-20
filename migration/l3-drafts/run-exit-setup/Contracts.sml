(* run_primitive offsets 7378..7391: AUIPC, ADDI, C.LI, C.LI, C.LI. *)
Definition runExitSetupBytes_def:
 runExitSetupBytes : (word64 # word8) list =
   [(0x1f752w,0x97w);(0x1f753w,0xa5w);(0x1f754w,0x03w);(0x1f755w,0x00w);
    (0x1f756w,0x93w);(0x1f757w,0x85w);(0x1f758w,0x85w);(0x1f759w,0xcbw);
    (0x1f75aw,0x69w);(0x1f75bw,0x46w);
    (0x1f75cw,0x85w);(0x1f75dw,0x46w);
    (0x1f75ew,0x69w);(0x1f75fw,0x4aw)]
End
Definition runExitSetupCode_def:
 runExitSetupCode m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) runExitSetupBytes
End
val goals = [
 ("exit_setup_0", “!m ex r st. runExitSetupCode m ex /\ bareStateL3021 m r 0x1f752w st ==>
   bareStateL3021 m ((11 =+ 0x59752w) r) 0x1f756w (Next st) /\ hostFrameL3021 st (Next st)”),
 ("exit_setup_1", “!m ex r st. runExitSetupCode m ex /\ bareStateL3021 m r 0x1f756w st ==>
   bareStateL3021 m ((11 =+ (r 11 - 0x348w)) r) 0x1f75aw (Next st) /\ hostFrameL3021 st (Next st)”),
 ("exit_setup_2", “!m ex r st. runExitSetupCode m ex /\ bareStateL3021 m r 0x1f75aw st ==>
   bareStateL3021 m ((12 =+ 26w) r) 0x1f75cw (Next st) /\ hostFrameL3021 st (Next st)”),
 ("exit_setup_3", “!m ex r st. runExitSetupCode m ex /\ bareStateL3021 m r 0x1f75cw st ==>
   bareStateL3021 m ((13 =+ 1w) r) 0x1f75ew (Next st) /\ hostFrameL3021 st (Next st)”),
 ("exit_setup_4", “!m ex r st. runExitSetupCode m ex /\ bareStateL3021 m r 0x1f75ew st ==>
   bareStateL3021 m ((20 =+ 26w) r) 0x1f760w (Next st) /\ hostFrameL3021 st (Next st)”),
 ("exit_setup_composed", “!m ex r st. runExitSetupCode m ex /\ bareStateL3021 m r 0x1f752w st ==>
   let post = FUNPOW Next 5 st in
   bareStateL3021 m ((20 =+ 26w) ((13 =+ 1w) ((12 =+ 26w) ((11 =+ 0x5940aw) r)))) 0x1f760w post /\
   hostFrameL3021 st post”),
 ("exit_setup_witness", “!r. ?m ex st. runExitSetupCode m ex /\ bareStateL3021 m r 0x1f752w st /\ ~st.done”)
];
