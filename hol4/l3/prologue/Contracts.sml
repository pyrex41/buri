Definition prologueEntry021_def:
 prologueEntry021 m ex regs st <=>
   bareStateL3021 m regs 0x1da40w st /\
   stackCode021 m ex /\ selectorCode021 m ex /\ enterCode021 m ex /\
   selectorTable021 m /\ stackLayout021 ex (regs 10) (regs 8) (regs 2) /\
   enterLayout021 (regs 2 - 16w) (regs 10 + 968w) /\
   (!p. (ex p \/ w2n (p - regs 8) < 40 \/ w2n (p - 0x60588w) < 2384 \/
         w2n (p - 0x1da40w) < 62 \/ w2n (p - 0x1da80w) < 8190) ==>
        4 <= w2n (p - (regs 10 + 968w)))
End

Definition prologueCount021_def:
 prologueCount021 (i:word64) : word64 =
   if w2n i < 149 then sw2sw (EL (w2n i) selectorArities021) else 0w
End

Definition prologueMem021_def:
 prologueMem021 put m (regs:num -> word64) =
   publish32_021 put (stackMem021 put m (regs 2) (regs 8) (regs 1))
     (regs 10 + 968w) (prologueCount021 (regs 11))
End

val goals = [
 ("primitive_prologue", “!m ex regs st.
   prologueEntry021 m ex regs st ==>
   let post = FUNPOW Next (if w2n (regs 11) < 149 then 16 else 11) st in
   let m' = prologueMem021 SOME m regs in
   let sp = regs 2 - 16w in
   let r = selectorRegs021 ((2 =+ sp) regs) (prologueCount021 (regs 11))
             (if w2n (regs 11) < 149 then 0x60588w else 148w) in
   bareStateL3021 m' ((1 =+ 0x1da72w) ((10 =+ regs 10) r)) 0x1da80w post /\
   epilogueFrame021 m' sp (regs 8) (regs 1) /\
   readLE021 4 m' (regs 10 + 968w) = SOME (prologueCount021 (regs 11) && 0xffffffffw) /\
   (!p. stackLive021 ex (regs 10) (regs 8) p /\ 4 <= w2n (p - (regs 10 + 968w)) ==>
       m' p = m p /\ post.MEM8 p = st.MEM8 p) /\
   post.MEM8 = prologueMem021 I st.MEM8 regs /\ post.procID = st.procID /\
   post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("prologue_witness", “!selector ret. ?m ex regs st.
   prologueEntry021 m ex regs st /\ regs 11 = selector /\ regs 1 = ret /\
   regs 9 = regs 10 /\ epilogueCode021 m ex /\ ~st.done”)
];
