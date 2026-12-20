(* The two full snapshots fill the previously unobserved interval.
   Blocks.sml checks these extra bytes separately for each operation. *)
Definition jumpBytes021_def:
 jumpBytes021 sub : (word64 # word8) list =
   if sub then [(0x13df66w,0x6fw); (0x13df67w,0x80w);
                (0x13df68w,0xc2w); (0x13df69w,0xa5w)]
   else [(0x13d836w,0x6fw); (0x13d837w,0x80w);
         (0x13d838w,0xd2w); (0x13d839w,0x98w)]
End

Definition fullBlock021_def:
 fullBlock021 sub m ex <=>
   installed021 sub m ex /\ EVERY (λ(a,b). m a = SOME b /\ ex a) (jumpBytes021 sub)
End

(* RV64 with IALIGN=16. Only JAL with rd=x0. *)
Definition jalZero021_def:
 jalZero021 (pc:word64) (ins:word32) =
   if word_bit 0 pc \/ rv_field ins 0 12 <> 111 then NONE
   else SOME (pc + rv_signed 21
        (rv_field ins 31 1 * 1048576 + rv_field ins 12 8 * 4096 +
         rv_field ins 20 1 * 2048 + rv_field ins 21 10 * 2))
End

Definition countTransfer021_def:
 countTransfer021 sub m ex regs =
   case byteRun021 2 m ex (entry_pc021 sub) regs of NONE => NONE
   | SOME (pc,post) =>
     case fetchBytes021 m ex pc of NONE => NONE
     | SOME ins => OPTION_MAP (λdest. (dest,post)) (jalZero021 pc ins)
End

val goals = goals @ [
 ("count_transfer", “!sub m ex regs.
    fullBlock021 sub m ex /\ regs 12 <> 2w ==>
    countTransfer021 sub m ex regs =
       SOME (0x661c2w, λi. if i = 0 then 0w else if i = 6 then 2w else regs i)”),
 ("block_witness", “!sub. ?m ex. fullBlock021 sub m ex”)
];
