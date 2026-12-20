(* run_primitive at ELF offset 0xda80. The 16-byte frame setup ends
   before the four-byte ADDI at 0x1da90. BGEU starts at 0x1da94. *)
Definition runStackBytes021_def:
 runStackBytes021 : (word64 # word8) list =
   [(0x1da80w,0x71w);(0x1da81w,0x71w);(0x1da82w,0x06w);(0x1da83w,0xf5w);
    (0x1da84w,0x22w);(0x1da85w,0xf1w);(0x1da86w,0x26w);(0x1da87w,0xedw);
    (0x1da88w,0x4aw);(0x1da89w,0xe9w);(0x1da8aw,0x4ew);(0x1da8bw,0xe5w);
    (0x1da8cw,0x52w);(0x1da8dw,0xe1w);(0x1da8ew,0xd6w);(0x1da8fw,0xfcw)]
End

Definition runStackCode021_def:
 runStackCode021 m ex <=> EVERY (λ(p,b). m p = SOME b /\ ex p) runStackBytes021
End

Definition runLimitCode021_def:
 runLimitCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p)
     [(0x1da90w,0x13w);(0x1da91w,0x06w);(0x1da92w,0x40w);(0x1da93w,0x09w)]
End

(* sp is the incoming x2 at run_primitive. The caller saved fp and its
   return link at sp and sp+8. The 149 signed 32-bit jump displacements
   at 0x5d5a0 are distinct from the primitive records at 0x60588. *)
Definition runStackLive021_def:
 runStackLive021 ex vm fp (sp:word64) p <=>
    stackLive021 ex vm fp p \/ w2n (p - 0x5d5a0w) < 596 \/ w2n (p - sp) < 16
End

Definition runStackLayout021_def:
 runStackLayout021 ex vm fp (sp:word64) <=>
   sp && 7w = 0w /\
   (!p. runStackLive021 ex vm fp sp p ==> 176 <= w2n (p - (sp - 176w)))
End

(* Writes follow the seven C.SDSP instructions in program order. *)
Definition runStackMem021_def:
 runStackMem021 put m (regs:num -> word64) =
   let base = regs 2 - 176w in
   let m1 = storeLE021 put m (base + 168w) (regs 1) in
   let m2 = storeLE021 put m1 (base + 160w) (regs 8) in
   let m3 = storeLE021 put m2 (base + 152w) (regs 9) in
   let m4 = storeLE021 put m3 (base + 144w) (regs 18) in
   let m5 = storeLE021 put m4 (base + 136w) (regs 19) in
   let m6 = storeLE021 put m5 (base + 128w) (regs 20) in
   storeLE021 put m6 (base + 120w) (regs 21)
End

Definition runStackSaved021_def:
 runStackSaved021 m (base:word64) (regs:num -> word64) <=>
   readLE021 8 m (base + 168w) = SOME (regs 1) /\
   readLE021 8 m (base + 160w) = SOME (regs 8) /\
   readLE021 8 m (base + 152w) = SOME (regs 9) /\
   readLE021 8 m (base + 144w) = SOME (regs 18) /\
   readLE021 8 m (base + 136w) = SOME (regs 19) /\
   readLE021 8 m (base + 128w) = SOME (regs 20) /\
   readLE021 8 m (base + 120w) = SOME (regs 21)
End

val goals = [
 ("run_stack", “!m ex regs st fp.
   runStackCode021 m ex /\ runStackLayout021 ex (regs 10) fp (regs 2) /\
   bareStateL3021 m regs 0x1da80w st ==>
   let post = FUNPOW Next 8 st in
   let base = regs 2 - 176w in
   let m' = runStackMem021 SOME m regs in
   bareStateL3021 m' ((2 =+ base) regs) 0x1da90w post /\
   base && 7w = 0w /\ (base && 15w = regs 2 && 15w) /\
   runStackSaved021 m' base regs /\
   (!ret. epilogueFrame021 m (regs 2) fp ret ==> epilogueFrame021 m' (regs 2) fp ret) /\
   (!p. runStackLive021 ex (regs 10) fp (regs 2) p ==>
        m' p = m p /\ post.MEM8 p = st.MEM8 p) /\
   post.MEM8 = runStackMem021 I st.MEM8 regs /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("run_limit", “!m ex regs st.
   runLimitCode021 m ex /\ bareStateL3021 m regs 0x1da90w st ==>
   bareStateL3021 m ((12 =+ 148w) regs) 0x1da94w (Next st) /\ hostFrameL3021 st (Next st)”),
 ("run_stack_witness", “!selector ret. ?m ex regs st fp.
   runStackCode021 m ex /\ runLimitCode021 m ex /\
   runStackLayout021 ex (regs 10) fp (regs 2) /\
   bareStateL3021 m regs 0x1da80w st /\ regs 2 && 15w = 0w /\
   regs 1 = 0x1da72w /\ regs 11 = selector /\ regs 8 = regs 10 /\ regs 9 = regs 10 /\
   epilogueFrame021 m (regs 2) fp ret /\ epilogueCode021 m ex /\
   epilogueLayout021 (regs 2) (regs 10 + 968w) /\ ~st.done”)
];
