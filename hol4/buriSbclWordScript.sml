open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory
     int_bitwiseTheory buriSbclLayoutTheory;
val _ = new_theory "buriSbclWord";

Definition modulus_def:
  modulus = (2:int) ** Num img_n_word_bits
End
Definition half_def:
  half = (2:int) ** Num (img_n_word_bits - 1)
End
Definition word_ok_def:
  word_ok (w : int) = (0 <= w /\ w < modulus)
End
Definition wrap_def:
  wrap (z : int) = (z % modulus)
End
Definition swrap_def:
  swrap (z : int) = ((z + half) % modulus - half)
End
Definition fixnum_factor_def:
  fixnum_factor = (2:int) ** Num img_n_fixnum_tag_bits
End
Definition lowtag_def:
  lowtag (w : int) = int_and w img_lowtag_mask
End
Definition fx_range_def:
  fx_range (z : int) = (img_most_negative_fixnum <= z /\ z <= img_most_positive_fixnum)
End
Definition fx_rangeb_def:
  fx_rangeb (z : int) = (img_most_negative_fixnum <= z /\ z <= img_most_positive_fixnum)
End
Definition fx_enc_def:
  fx_enc (z : int) = (wrap (z * fixnum_factor))
End
Definition fx_dec_def:
  fx_dec (w : int) = (swrap w / fixnum_factor)
End
Definition fixnum_tagged_def:
  fixnum_tagged (w : int) = (int_and w img_fixnum_tag_mask = 0)
End

val goals = [
 ("sbcl_word_layout", ``img_n_word_bits = 64 /\ modulus = 18446744073709551616 /\ half = 9223372036854775808 /\
  img_n_fixnum_tag_bits = 1 /\ fixnum_factor = 2 /\ img_fixnum_tag_mask = 1 /\
  img_fixnum_tag_mask = fixnum_factor - 1 /\ img_n_fixnum_bits + img_n_fixnum_tag_bits = img_n_word_bits /\
  img_lowtag_mask = 15 /\ img_n_lowtag_bits = 4 /\
  img_most_positive_fixnum = 4611686018427387903 /\ img_most_negative_fixnum = -4611686018427387904 /\
  img_most_positive_fixnum = ((2:int) ** Num (img_n_fixnum_bits - 1)) - 1 /\
  img_most_negative_fixnum = -((2:int) ** Num (img_n_fixnum_bits - 1)) /\
  src_n_word_bits = img_n_word_bits /\ src_n_lowtag_bits = img_n_lowtag_bits``),
 ("fx_rangeb_spec", ``!z. fx_rangeb z = T <=> fx_range z``),
 ("wrap_ok", ``!z. word_ok (wrap z)``),
 ("swrap_small", ``!z. -half <= z /\ z < half ==> swrap (wrap z) = z``),
 ("swrap_range", ``!z. -half <= swrap z /\ swrap z < half``),
 ("fx_enc_word", ``!z. word_ok (fx_enc z)``),
 ("fx_enc_tagged", ``!z. fixnum_tagged (fx_enc z)``),
 ("fixnum_lowtag_even", ``!w. fixnum_tagged w <=> int_bit 0 w = F``),
 ("fx_enc_even", ``!z. int_bit 0 (fx_enc z) = F``),
 ("fx_dec_enc", ``!z. fx_range z ==> fx_dec (fx_enc z) = z``),
 ("fx_enc_inj", ``!x y. fx_range x ==> fx_range y ==> fx_enc x = fx_enc y ==> x = y``),
 ("fx_enc_dec", ``!w. word_ok w ==> fixnum_tagged w ==> fx_range (fx_dec w) /\ fx_enc (fx_dec w) = w``),
 ("fx_enc_signed", ``!z. fx_range z ==> swrap (fx_enc z) = z * 2``),
 ("fx_add_wrap", ``!x y. wrap (fx_enc x + fx_enc y) = fx_enc (x + y)``),
 ("fx_add_no_overflow_iff", ``!x y. fx_range x ==> fx_range y ==>
  (-half <= swrap (fx_enc x) + swrap (fx_enc y) /\
    swrap (fx_enc x) + swrap (fx_enc y) < half <=> fx_range (x + y))``),
 ("tag_or_iff", ``!a b.
  int_and (int_or a b) img_fixnum_tag_mask = 0 <=> fixnum_tagged a /\ fixnum_tagged b``),
 ("lowtag_mod", ``!w. lowtag w = w % 16``),
 ("lowtag_range", ``!w. 0 <= lowtag w /\ lowtag w < 16``),
 ("slot_aligned", ``!t w i. lowtag w = t ==> (w - t + 8 * i) % 8 = 0``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL SbclWord.SbclWord." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SbclWord.SbclWord." goals;
val _ = export_theory();

