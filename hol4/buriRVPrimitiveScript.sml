open HolKernel Parse boolLib bossLib arithmeticTheory listTheory;
val _ = new_theory "buriRVPrimitive";

Definition le_bytes_def:
  (le_bytes [] = 0:num) /\
  (le_bytes (b::bs) = b + 256 * le_bytes bs)
End

(* File offsets in the pinned single load segment. Last four bytes are padding. *)
Definition primitive_record_def:
  primitive_record slot off record name_off payload name arity <=>
    slot < 149 /\ off = 329096 + slot * 16 /\ LENGTH record = 16 /\
    EVERY (\b. b < 256) (record ++ payload) /\
    le_bytes (TAKE 8 record) = 65536 + name_off /\
    le_bytes (TAKE 4 (DROP 8 record)) = arity /\
    name_off + LENGTH payload <= 337648 /\
    ~MEM 0 name /\ payload = name ++ [0]
End

val _ = export_theory ();
