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

(* Input hashes come from the release's XXH3 implementation. *)
Definition image_checksum_def:
  (image_checksum h [] = h:num) /\
  (image_checksum h (x::xs) =
     image_checksum ((31 * h + x) MOD 18446744073709551616) xs)
End

Definition image_prefix_def:
  image_prefix header hashes <=>
    LENGTH header = 120 /\ LENGTH hashes = 149 /\
    TAKE 8 header = [83;74;72;73;8;0;0;0] /\
    le_bytes (TAKE 8 (DROP 40 header)) = 8 /\
    le_bytes (TAKE 8 (DROP 104 header)) = 147 /\
    le_bytes (DROP 112 header) = image_checksum 0 (TAKE 147 hashes)
End
val _ = export_theory ();
