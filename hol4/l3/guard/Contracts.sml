(* No restriction on privilege, pending timer bits or the global enable.
   Timer updates can set pending bits, but all six sources are masked. *)
Definition maskedL3021_def:
 maskedL3021 (st:riscv_state) <=>
   ~(MCSR st).mie.STIE /\ ~(MCSR st).mie.SSIE /\
   ~(MCSR st).mie.HTIE /\ ~(MCSR st).mie.HSIE /\
   ~(MCSR st).mie.MTIE /\ ~(MCSR st).mie.MSIE
End

(* Relate a partial byte map and arbitrary Buri registers to one active
   processor. Register zero ignores the supplied value, as in rv_step. *)
Definition bareStateL3021_def:
 bareStateL3021 m (regs:num -> word64) pc (st:riscv_state) <=>
   PC st = pc /\ NextFetch st = NONE /\
   (MCSR st).mcpuid.ArchBase = 2w /\ (MCSR st).mstatus.VM = 0w /\
   (MCSR st).mtohost = 0w /\ maskedL3021 st /\
   (!a b. m a = SOME b ==> st.MEM8 a = b) /\
   (!r. GPR r st = if r = 0w then 0w else regs (w2n r))
End

Definition hostFrameL3021_def:
 hostFrameL3021 (st:riscv_state) (post:riscv_state) <=>
   post.procID = st.procID /\ post.MEM8 = st.MEM8 /\
   post.done = st.done /\ post.c_ExitCode = st.c_ExitCode /\
   (MCSR post).mtohost = (MCSR st).mtohost
End

Definition countRegsL3021_def:
 countRegsL3021 (regs:num -> word64) i =
   if i = 0 then 0w else if i = 6 then 2w else regs i
End

(* The installed bytes determine both instruction words. No Fetch or
   Decode result is assumed. The BEQ also stands alone for arbitrary x6. *)
val goals = [
 ("entry_li", “!sub m ex regs st.
   fullBlock021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub) st ==>
   bareStateL3021 m (countRegsL3021 regs) (entry_pc021 sub + 2w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("entry_beq", “!sub m ex regs st.
   fullBlock021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub + 2w) st ==>
   bareStateL3021 m regs
      (entry_pc021 sub + (if regs 12 = regs 6 then 10w else 6w)) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("arity_pair", “!sub m ex regs st.
   fullBlock021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub) st ==>
   bareStateL3021 m (countRegsL3021 regs)
      (entry_pc021 sub + (if regs 12 = 2w then 10w else 6w)) (Next (Next st)) /\
   hostFrameL3021 st (Next (Next st))”)
];

val goals = goals @ [
 ("arity_witness", “!sub regs. ?m ex st.
   fullBlock021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub) st”),
 ("arity_wrong", “!sub m ex regs st.
   fullBlock021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub) st /\
   regs 12 <> 2w ==> PC (Next (Next (Next st))) = 0x661c2w”)
];
