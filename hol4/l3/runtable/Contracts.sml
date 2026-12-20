(* The table contains 149 little-endian signed displacements from 0x5d5a0. *)
Definition runOffset021_def:
 runOffset021 (table:word8 list) (i:word64) :word32 =
    let n = 4 * w2n i in
      ((EL (n + 3) table @@ EL (n + 2) table) :word16) @@
      ((EL (n + 1) table @@ EL n table) :word16)
End

Definition runDestination021_def:
 runDestination021 (raw:word32) :word64 = (0x5d5a0w + sw2sw raw) && ~~~1w
End

(* First two slots of migration/rv64-run-table.json. *)
Definition arithmeticPrefix021_def:
 arithmeticPrefix021 (table:word8 list) <=>
    TAKE 8 table = [0x94w;6w;0xfcw;0xffw;0x94w;6w;0xfcw;0xffw]
End

val goals = [
 ("table_lookup", “!table m i.
   runTable021 table m /\ w2n i < 149 ==>
   runSlot021 m i (runOffset021 table i)”),
 ("arithmetic_slots", “!table m i.
   runTable021 table m /\ arithmeticPrefix021 table /\ (i = 0w \/ i = 1w) ==>
   runSlot021 m i 0xfffc0694w /\ runOffset021 table i = 0xfffc0694w /\
   runDestination021 (runOffset021 table i) = 0x1dc34w”)
];
