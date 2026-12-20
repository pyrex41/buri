Definition callEntry021_def:
 callEntry021 sub m ex regs y ret st <=>
   overflowEntry021 sub m ex regs y ret st /\ stubInput021 m ex /\
   EVERY (λd. stubLayout021 (regs 9 + d)) [0w;16w;24w;56w;64w]
End

val goals = [
 ("overflow_heap", “!sub m ex regs y ret st.
   overflowEntry021 sub m ex regs y ret st ==>
   GPR 19w (FUNPOW Next 30 st) = regs 19”),
 ("overflow_call", “!sub m ex regs y ret st.
   callEntry021 sub m ex regs y ret st ==>
   let post = FUNPOW Next 33 st in
   PC post = 0x1da40w /\ GPR 1w post = 0x661a0w /\ GPR 8w post = regs 8 /\
   GPR 9w post = regs 9 /\ GPR 10w post = regs 9 /\
   GPR 11w post = (if sub then 1w else 0w) /\ GPR 13w post = regs 8 + 40w /\
   GPR 18w post = entry_pc021 sub + 254w /\ GPR 19w post = regs 19 /\
   (?r. bareStateL3021 (storeLE021 SOME (transferMem021 SOME m (regs 8) (regs 9) (regs 18) y) (regs 9) (regs 19)) r 0x1da40w post) /\
   post.MEM8 = storeLE021 I (transferMem021 I st.MEM8 (regs 8) (regs 9) (regs 18) y) (regs 9) (regs 19) /\ post.procID = st.procID /\
   post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("call_witness", “!sub ret. ?m ex regs y st.
    callEntry021 sub m ex regs y ret st /\ ~st.done”)
];
