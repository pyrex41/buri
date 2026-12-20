open HolKernel Parse boolLib bossLib integerTheory intLib bitTheory buriChezLayoutTheory;
val _ = new_theory "buriChezWord";

Definition modulus_def:
 modulus = (2:int) ** Num ptr_bits
End
Definition half_def:
 half = (2:int) ** Num (ptr_bits - 1)
End
Definition word_ok_def:
 word_ok w <=> 0 <= w /\ w < modulus
End
Definition wrap_def:
 wrap z = z % modulus
End
Definition swrap_def:
 swrap z = (z + half) % modulus - half
End
Definition fx_range_def:
 fx_range z <=> most_negative_fixnum <= z /\ z <= most_positive_fixnum
End
Definition fx_rangeb_def:
 fx_rangeb z = (most_negative_fixnum <= z /\ z <= most_positive_fixnum)
End
Definition fx_enc_def:
 fx_enc z = wrap (z * fixnum_factor)
End
Definition fx_dec_def:
 fx_dec w = swrap w / fixnum_factor
End

(* All uses of Z.land have the pinned mask 7. Reduction modulo 8
   selects the low three bits even for negative inputs to Z.lor. *)
Definition chez_mask_def:
 chez_mask (w:int) =
   &(BITWISE 3 (\x y. x /\ y) (Num (w % 8)) (Num mask_fixnum)) : int
End
Definition chez_mask_or_def:
 chez_mask_or (a:int) (b:int) =
   chez_mask (&(BITWISE 3 (\x y. x \/ y) (Num (a % 8)) (Num (b % 8))))
End
Definition fixnum_tagged_def:
 fixnum_tagged w <=> chez_mask w = type_fixnum
End

val goals = [
 ("chez_fixnum_layout", ``ptr_bits = 64 /\ def_ptr_bits = ptr_bits /\ fixnum_offset = 3 /\
  fixnum_bits + fixnum_offset = ptr_bits /\ fixnum_factor = 2 ** Num fixnum_offset /\
  mask_fixnum = fixnum_factor - 1 /\ mask_fixnum = typemod - 1 /\ type_fixnum = 0 /\
  cm_type_fixnum = type_fixnum /\ typemod = cm_typemod /\ typemod = 2 ** Num primary_type_bits /\
  most_positive_fixnum = 2 ** Num (fixnum_bits - 1) - 1 /\
  most_negative_fixnum = ~(2 ** Num (fixnum_bits - 1))``),
 ("chez_word_layout", ``modulus = 18446744073709551616 /\ half = 9223372036854775808 /\
  fixnum_factor = 8 /\ mask_fixnum = 7 /\
  most_positive_fixnum = 1152921504606846975 /\ most_negative_fixnum = ~1152921504606846976``),
 ("fx_rangeb_spec", ``!z. fx_rangeb z = T <=> fx_range z``),
 ("wrap_ok", ``!z. word_ok (wrap z)``),
 ("swrap_small", ``!z. ~half <= z /\ z < half ==> swrap (wrap z) = z``),
 ("swrap_wrap", ``!z. swrap (wrap z) = swrap z``),
 ("swrap_range", ``!z. ~half <= swrap z /\ swrap z < half``),
 ("fx_enc_word", ``!z. word_ok (fx_enc z)``),
 ("fx_enc_tagged", ``!z. fixnum_tagged (fx_enc z)``),
 ("fx_dec_enc", ``!z. fx_range z ==> fx_dec (fx_enc z) = z``),
 ("fx_enc_inj", ``!x y. fx_range x ==> fx_range y ==> fx_enc x = fx_enc y ==> x = y``),
 ("fx_enc_dec", ``!w. word_ok w ==> fixnum_tagged w ==>
  fx_range (fx_dec w) /\ fx_enc (fx_dec w) = w``),
 ("fx_enc_signed", ``!z. fx_range z ==> swrap (fx_enc z) = z * 8``),
 ("fx_add_wrap", ``!x y. wrap (fx_enc x + fx_enc y) = fx_enc (x + y)``),
 ("fx_add_no_overflow_iff", ``!x y. fx_range x ==> fx_range y ==>
  (~half <= swrap (fx_enc x) + swrap (fx_enc y) /\ swrap (fx_enc x) + swrap (fx_enc y) < half <=> fx_range (x + y))``),
 ("fx_add_in_range", ``!x y. fx_range x ==> fx_range y ==> fx_range (x + y) ==>
  swrap (fx_enc x) + swrap (fx_enc y) = swrap (fx_enc (x + y))``),
 ("tag_or_iff", ``!a b.
  chez_mask_or a b = 0 <=> fixnum_tagged a /\ fixnum_tagged b``),
 ("fx_or_tag", ``!x y. chez_mask_or (fx_enc x) (fx_enc y) = 0``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ChezWord.ChezWord." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezWord.ChezWord." goals;
val _ = export_theory();
