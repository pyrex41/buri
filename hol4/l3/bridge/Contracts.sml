Definition helperLive021_def:
 helperLive021 (ex:word64 -> bool) (fp:word64) p <=>
    ex p \/ w2n (p - fp) < 40 \/ w2n (p - 0x60588w) < 2384 \/
    w2n (p - 0x1da40w) < 62 \/ w2n (p - 0x1da80w) < 8190
End

Definition helperLayout021_def:
 helperLayout021 ex (fp:word64) vm sp <=>
    stackLayout021 ex vm fp sp /\ enterLayout021 (sp - 16w) (vm + 968w) /\
    (!p. helperLive021 ex fp p ==>
       4 <= w2n (p - (vm + 968w)) /\
       EVERY (λd. 8 <= w2n (p - (vm + d))) [0w;16w;24w;56w;64w])
End

Definition helperImage021_def:
 helperImage021 (image:word8 list) m ex <=>
    stackCode021 m ex /\ selectorCode021 m ex /\ enterCode021 m ex /\
    epilogueCode021 m ex /\ selectorTable021 m /\ LENGTH image = 8190 /\
    (!p. w2n (p - 0x1da80w) < 8190 ==>
         m p = SOME (EL (w2n (p - 0x1da80w)) image) /\ ex p)
End

Definition bridgeEntry021_def:
 bridgeEntry021 sub image m ex regs y ret st <=>
    callEntry021 sub m ex regs y ret st /\ helperImage021 image m ex /\
    helperLayout021 ex (regs 8) (regs 9) (regs 2)
End

Definition callMem021_def:
 callMem021 put m (regs:num -> word64) y =
   storeLE021 put (transferMem021 put m (regs 8) (regs 9) (regs 18) y) (regs 9) (regs 19)
End

Definition bridgeMem021_def:
 bridgeMem021 put m (regs:num -> word64) y =
   publish32_021 put
     (stackMem021 put (callMem021 put m regs y) (regs 2) (regs 8) 0x661a0w)
     (regs 9 + 968w) 2w
End

val goals = [
 ("helper_install", “!sub image m ex regs y ret st.
   bridgeEntry021 sub image m ex regs y ret st ==>
   let post = FUNPOW Next 33 st in
   let m' = callMem021 SOME m regs y in
   helperImage021 image m' ex /\
   (?r. prologueEntry021 m' ex r post /\ r 2 = regs 2 /\ r 8 = regs 8 /\
        r 9 = regs 9 /\ r 10 = regs 9 /\ r 1 = 0x661a0w /\
        r 11 = (if sub then 1w else 0w) /\ r 18 = entry_pc021 sub + 254w /\ r 19 = regs 19) /\
   (!p. helperLive021 ex (regs 8) p ==> m' p = m p /\ post.MEM8 p = st.MEM8 p)”),
 ("overflow_run", “!sub image m ex regs y ret st.
   bridgeEntry021 sub image m ex regs y ret st ==>
   let post = FUNPOW Next 49 st in
   let m' = bridgeMem021 SOME m regs y in
   PC post = 0x1da80w /\ GPR 1w post = 0x1da72w /\ GPR 2w post = regs 2 - 16w /\
   GPR 8w post = regs 9 /\ GPR 9w post = regs 9 /\ GPR 10w post = regs 9 /\
   GPR 11w post = (if sub then 1w else 0w) /\ GPR 18w post = entry_pc021 sub + 254w /\
   GPR 19w post = regs 19 /\ (?r. bareStateL3021 m' r 0x1da80w post) /\
   helperImage021 image m' ex /\ epilogueFrame021 m' (regs 2 - 16w) (regs 8) 0x661a0w /\
   readLE021 4 m' (regs 9 + 968w) = SOME 2w /\
   (!p. helperLive021 ex (regs 8) p ==> m' p = m p /\ post.MEM8 p = st.MEM8 p) /\
   post.MEM8 = bridgeMem021 I st.MEM8 regs y /\ post.procID = st.procID /\
   post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("bridge_witness", “!sub image ret. LENGTH image = 8190 ==>
   ?m ex regs y st. bridgeEntry021 sub image m ex regs y ret st /\ ~st.done”)
];
