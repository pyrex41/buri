Definition overflowEntry021_def:
 overflowEntry021 sub m ex regs y ret st <=>
   fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\
   bareStateL3021 m regs (entry_pc021 sub) st /\
   reloadFirst021 sub m ex /\ reloadSecond021 sub m ex /\ retagCode021 sub m ex /\
   transferInput021 sub m ex (regs 8) (regs 18) y /\
   transferLayout021 sub (regs 8) (regs 9) /\
   regs 18 && 3w = 0w /\ y && 3w = 0w /\ ~fit021 (value021 sub (regs 18) y)
End

val goals = [
 ("overflow_transfer", “!sub m ex regs y ret st.
   overflowEntry021 sub m ex regs y ret st ==>
   let post = FUNPOW Next 30 st in
   let m' = transferMem021 SOME m (regs 8) (regs 9) (regs 18) y in
   PC post = 0x66196w /\ GPR 1w post = y /\ GPR 8w post = regs 8 /\
   GPR 9w post = regs 9 /\ GPR 11w post = (if sub then 1w else 0w) /\
   GPR 13w post = regs 8 + 40w /\ GPR 18w post = entry_pc021 sub + 254w /\
   (?r. bareStateL3021 m' r 0x66196w post) /\
   transferInput021 sub m' ex (regs 8) (regs 18) y /\
   post.MEM8 = transferMem021 I st.MEM8 (regs 8) (regs 9) (regs 18) y /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("overflow_witness", “!sub ret. ?m ex regs y st.
   overflowEntry021 sub m ex regs y ret st /\ ~st.done”)
];
