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
(* v0.21 src/runtime/image.c through the initial extent checks.
   File size is the nonnegative result of a successful ftell. *)
Definition image_field_def:
 image_field hdr i = le_bytes (TAKE 8 (DROP (8*i) hdr))
End
Definition symbol_stride_def:
 symbol_stride program heap =
   if program > 134217728 \/ heap > 134217728 then 24:num else 20
End
Definition image_extents_def:
 image_extents size symbols program heap cells consts globals free_slot =
   let stride = symbol_stride program heap;
       left = size - 136;
       count = symbols DIV 4;
       space = left - count * stride;
       rest = space - (program + heap) * 8
   in if size < 136 \/ symbols MOD 4 <> 0 \/ count > left DIV stride \/
         free_slot > count \/ cells > 536870910 \/
         ((symbols <> 0 \/ cells <> 0) /\ cells <> 2 * (count + 1)) \/
         consts > 4294967295 \/ globals < 1 \/ globals > 268435455 \/
         program > space DIV 8 \/ heap > space DIV 8 - program \/
         rest MOD 4 <> 0 \/ rest < 24
      then NONE
      else SOME (120 + count * stride,120 + count * stride + program * 8,rest)
End
Definition image_layout_def:
 image_layout file_size start build hdr trailer =
   let size = le_bytes (TAKE 8 trailer);
       magic = DROP 8 trailer
   in if LENGTH trailer <> 16 \/ LENGTH hdr <> 120 \/
         size > file_size \/ start + size <> file_size \/
         (magic <> [83;74;72;73;45;69;78;68] /\ magic <> [83;74;72;80;45;69;78;68]) \/
         TAKE 32 (DROP 8 hdr) <> build
      then NONE
      else image_extents size (image_field hdr 6) (image_field hdr 7)
        (image_field hdr 8) (image_field hdr 9) (image_field hdr 10)
        (image_field hdr 11) (image_field hdr 12)
End
val _ = export_theory ();
