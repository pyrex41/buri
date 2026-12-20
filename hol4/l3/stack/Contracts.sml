(* sj_primitive ELF prefix, file offset 55872. The range ends before
   li a2,148. Instruction installation is a premise, not a trace. *)
Definition stackBytes021_def:
 stackBytes021 : (word64 # word8) list =
   [(0x1da40w,0x41w);(0x1da41w,0x11w);
    (0x1da42w,0x06w);(0x1da43w,0xe4w);
    (0x1da44w,0x22w);(0x1da45w,0xe0w)]
End

Definition stackCode021_def:
 stackCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) stackBytes021
End

(* Distances are modular. Protect the published VM prefix through
   nargs_active, the five guest frame slots, the 149 16-byte dispatch
   entries, both locked ELF functions and every byte marked executable.
   The table base is 0x1da54 + 0x43000 - 1228. No table contents assumed. *)
Definition stackLive021_def:
 stackLive021 (ex:word64 -> bool) (vm:word64) (fp:word64) p <=>
   ex p \/ w2n (p - vm) < 972 \/ w2n (p - fp) < 40 \/
   w2n (p - 0x60588w) < 2384 \/
   w2n (p - 0x1da40w) < 62 \/ w2n (p - 0x1da80w) < 8190
End

Definition stackLayout021_def:
 stackLayout021 ex vm fp (sp:word64) <=>
   sp && 7w = 0w /\
   (!p. stackLive021 ex vm fp p ==> 16 <= w2n (p - (sp - 16w)))
End

Definition stackMem021_def:
 stackMem021 put m (sp:word64) saved ret =
   storeLE021 put (storeLE021 put m ((sp - 16w) + 8w) ret) (sp - 16w) saved
End

val goals = [
 ("primitive_stack", “!m ex regs st.
   stackCode021 m ex /\ stackLayout021 ex (regs 10) (regs 8) (regs 2) /\
   bareStateL3021 m regs 0x1da40w st ==>
   let post = FUNPOW Next 3 st in
   let sp = regs 2 - 16w in
   let m' = stackMem021 SOME m (regs 2) (regs 8) (regs 1) in
   bareStateL3021 m' ((2 =+ sp) regs) 0x1da46w post /\
   sp && 7w = 0w /\ epilogueFrame021 m' sp (regs 8) (regs 1) /\
   (!p. stackLive021 ex (regs 10) (regs 8) p ==>
        m' p = m p /\ post.MEM8 p = st.MEM8 p) /\
   post.MEM8 = stackMem021 I st.MEM8 (regs 2) (regs 8) (regs 1) /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("stack_witness", “!selector ret. ?m ex regs st.
   stackCode021 m ex /\ stackLayout021 ex (regs 10) (regs 8) (regs 2) /\
   bareStateL3021 m regs 0x1da40w st /\ regs 1 = ret /\ regs 11 = selector /\
   regs 9 = regs 10 /\ epilogueLayout021 (regs 2 - 16w) (regs 10 + 968w) /\
   epilogueCode021 m ex /\ ~st.done”)
];
