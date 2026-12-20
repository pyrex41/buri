(* RV64 instruction projection. Fetch retains the encoded length. L3
   stores branch and JAL displacements in units of two bytes. *)
Definition projectL3021_def:
 projectL3021 (ins:riscv$instruction) : buriRVEntryStep$rv_entry_op option =
   case ins of
     riscv$Load (riscv$LD (d,s,immbits)) => SOME (RVLoad (w2n d) (w2n s) (sw2sw immbits))
   | riscv$ArithI (riscv$ADDI (d,s,immbits)) => SOME (RVAddI (w2n d) (w2n s) (sw2sw immbits))
   | riscv$ArithI (riscv$ANDI (d,s,immbits)) => SOME (RVAndI (w2n d) (w2n s) (sw2sw immbits))
   | riscv$Branch (riscv$BEQ (s,t,dispbts)) =>
       SOME (RVBranch T (w2n s) (w2n t) (sw2sw dispbts << 1))
   | riscv$Branch (riscv$BNE (s,t,dispbts)) =>
       SOME (RVBranch F (w2n s) (w2n t) (sw2sw dispbts << 1))
   | riscv$Shift (riscv$SRLI (d,s,sh)) => SOME (RVShiftI (w2n d) (w2n s) (w2n sh))
   | riscv$ArithR (riscv$ADD (d,s,t)) => SOME (RVAdd (w2n d) (w2n s) (w2n t))
   | riscv$ArithR (riscv$SUB (d,s,t)) => SOME (RVSub (w2n d) (w2n s) (w2n t))
   | riscv$ArithR (riscv$OR (d,s,t)) => SOME (RVOr (w2n d) (w2n s) (w2n t))
   | riscv$ArithR (riscv$XOR (d,s,t)) => SOME (RVXor (w2n d) (w2n s) (w2n t))
   | riscv$ArithR (riscv$SLTU (d,s,t)) => SOME (RVSltu (w2n d) (w2n s) (w2n t))
   | riscv$Branch (riscv$JALR (d,s,immbits)) =>
       if d = 0w /\ immbits = 0w then SOME (RVJumpR (w2n s)) else NONE
   | _ => NONE
End

Definition jalL3021_def:
 jalL3021 (pc:word64) (ins:riscv$instruction) (dest:word64) <=>
   case ins of
     riscv$Branch (riscv$JAL (d,dispbts)) =>
       d = 0w /\ dest = pc + (sw2sw dispbts << 1)
   | _ => F
End
