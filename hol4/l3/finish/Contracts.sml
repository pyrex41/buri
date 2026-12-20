Definition ordinaryEntry021_def:
 ordinaryEntry021 sub m ex regs fp hp ret st <=>
   returnEntry021 sub m ex regs fp hp st /\ regs 10 <> 26w /\
   exitCode021 sub m ex /\ exitLayout021 sub fp /\ readLE021 8 m fp = SOME ret /\
   EVERY (λ(i,b). 4 <= w2n (entry_pc021 sub + i - (regs 8 + 968w))) exitBytes021 /\
   EVERY (λi. 4 <= w2n (fp + i - (regs 8 + 968w))) [0w;1w;2w;3w;4w;5w;6w;7w]
End

val goals = [
 ("ordinary_return", “!sub m ex regs fp hp ret st.
   ordinaryEntry021 sub m ex regs fp hp ret st ==>
   let post = FUNPOW Next 15 st in
   let m' = storeLE021 SOME (clear32_021 SOME m (regs 8 + 968w)) (fp + 32w) (regs 10) in
   PC post = ret && ~~~1w /\ GPR 2w post = regs 2 + 16w /\ GPR 8w post = fp /\
   GPR 9w post = regs 9 /\ GPR 10w post = regs 10 /\
   GPR 18w post = regs 10 /\ GPR 19w post = hp /\
   (?r. bareStateL3021 m' r (ret && ~~~1w) post) /\
   post.MEM8 = storeLE021 I (clear32_021 I st.MEM8 (regs 8 + 968w)) (fp + 32w) (regs 10) /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("ordinary_witness", “!sub hp result ret. result <> 26w ==>
   ?m ex regs fp st. ordinaryEntry021 sub m ex regs fp hp ret st /\ regs 10 = result /\ ~st.done”)
];
