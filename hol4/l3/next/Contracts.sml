(* JAL x0 schedules a branch with no link-register change. Next samples
   NextFetch after timers, before checking interrupts. In the BranchTo arm
   every interrupt result selects the same retirement sequence, using the
   state returned by checkInterrupts. *)
Definition jalRetireL3021_def:
 jalRetireL3021 (fetched:riscv_state) (dest:word64) =
   let scheduled = write'NextFetch (SOME (BranchTo dest)) fetched in
   let timed = checkTimers () scheduled in
   let checked = SND (checkInterrupts () timed) in
   tickClock () (write'PC dest (write'NextFetch NONE (incrInstret () checked)))
End

(* Successful L3 fetch of exactly the Buri-selected word is a premise.
   All fetch side effects are retained in fetched, with its PC specified.
   No assumption on the interrupt result, timers, Skip or register file. *)
val goals = [
 ("jal_next", “!sub m ex st ins fetched.
    fullBlock021 sub m ex /\
    PC st = entry_pc021 sub + 6w /\
    fetchBytes021 m ex (PC st) = SOME ins /\
    (MCSR (clear_logs () st)).mtohost = 0w /\
    Fetch () (clear_logs () st) = (F_Result (riscv$Word ins),fetched) /\
    PC fetched = entry_pc021 sub + 6w ==>
    jalZero021 (PC st) ins = SOME 0x661c2w /\
    Next st = jalRetireL3021 fetched 0x661c2w /\
    PC (Next st) = 0x661c2w”)
];

Definition bareBlockL3021_def:
 bareBlockL3021 sub m ex st <=>
   fullBlock021 sub m ex /\ PC st = entry_pc021 sub + 6w /\
   (MCSR st).mtohost = 0w /\ (MCSR st).mstatus.VM = 0w /\
   (!a b. m a = SOME b ==> st.MEM8 a = b)
End

val goals = goals @ [
 ("bare_jal", “!sub m ex st. bareBlockL3021 sub m ex st ==>
    ?ins fetched. fetchBytes021 m ex (PC st) = SOME ins /\
       Fetch () (clear_logs () st) = (F_Result (riscv$Word ins),fetched) /\
       PC fetched = PC st /\
       Next st = jalRetireL3021 fetched 0x661c2w /\
       PC (Next st) = 0x661c2w”),
 ("bare_witness", “!sub. ?m ex st. bareBlockL3021 sub m ex st”)
];
