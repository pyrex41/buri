val goals = [
 ("overflow_sp", “!sub m ex regs y ret st.
   overflowEntry021 sub m ex regs y ret st ==>
   GPR 2w (FUNPOW Next 30 st) = regs 2”),
 ("call_sp", “!sub m ex regs y ret st.
   callEntry021 sub m ex regs y ret st ==>
   GPR 2w (FUNPOW Next 33 st) = regs 2”),
 ("call_stack", “!sub m ex regs y ret st.
   callEntry021 sub m ex regs y ret st /\
   stackLayout021 ex (regs 9) (regs 8) (regs 2) ==>
   let post = FUNPOW Next 33 st in
   stackLayout021 ex (GPR 10w post) (GPR 8w post) (GPR 2w post)”),
 ("call_stack_witness", “!sub ret. ?m ex regs y st.
   callEntry021 sub m ex regs y ret st /\
   stackLayout021 ex (regs 9) (regs 8) (regs 2) /\ ~st.done”)
];
