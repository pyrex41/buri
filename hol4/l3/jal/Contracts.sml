(* dfn'JAL schedules the branch for the current processor. Its PC field
   does not yet change. Equality of the entire post-state constrains all
   other processors and all components besides this NextFetch slot. *)
Definition jalPostL3021_def:
 jalPostL3021 (beforeState:riscv_state) (afterState:riscv_state) dest <=>
   afterState = (beforeState with c_NextFetch :=
      ((beforeState.procID =+ SOME (BranchTo dest)) beforeState.c_NextFetch)) /\
   NextFetch afterState = SOME (BranchTo dest) /\
   PC afterState = PC beforeState /\
   (!r. GPR r afterState = GPR r beforeState)
End

(* Only the selected, fetched JAL x0 instruction is executed here.
   Buri supplies the bytes. The L3 state supplies the current PC. *)
Definition jalExecL3021_def:
 jalExecL3021 (st:riscv_state) (ins:word32) (dest:word64) <=>
   jalZero021 (PC st) ins = SOME dest /\
   jalL3021 (PC st) (Decode ins) dest /\
   (case Decode ins of
      riscv$Branch (riscv$JAL (rd,dispbts)) =>
        rd = 0w /\ jalPostL3021 st (dfn'JAL (rd,dispbts) st) dest
    | _ => F)
End

val goals = [
 ("jal_execution", “!sub m ex st.
    fullBlock021 sub m ex /\ PC st = entry_pc021 sub + 6w ==>
    case fetchBytes021 m ex (PC st) of
      NONE => F
    | SOME ins => jalExecL3021 st ins 0x661c2w”)
];
