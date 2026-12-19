open HolKernel Parse boolLib bossLib integerTheory intLib buriSbclLayoutTheory;
val _ = new_theory "buriSbclRepr";

(* Ground layout statements. HOL integer exponentiation takes a natural
   exponent. The imported img_n_lowtag_bits is the fixed integer 4. *)
val goals = [
 ("sbcl_source_matches_image", ``
  src_n_word_bits = img_n_word_bits /\ src_n_widetag_bits = img_n_widetag_bits /\
  src_n_lowtag_bits = img_n_lowtag_bits /\
  src_even_fixnum_lowtag = img_even_fixnum_lowtag /\ src_odd_fixnum_lowtag = img_odd_fixnum_lowtag /\
  src_instance_pointer_lowtag = img_instance_pointer_lowtag /\
  src_list_pointer_lowtag = img_list_pointer_lowtag /\
  src_fun_pointer_lowtag = img_fun_pointer_lowtag /\
  src_other_pointer_lowtag = img_other_pointer_lowtag /\
  src_other_immediate_0_lowtag = img_other_immediate_0_lowtag /\
  src_other_immediate_1_lowtag = img_other_immediate_1_lowtag /\
  src_other_immediate_2_lowtag = img_other_immediate_2_lowtag /\
  src_other_immediate_3_lowtag = img_other_immediate_3_lowtag /\
  src_bignum_widetag = img_bignum_widetag /\ src_ratio_widetag = img_ratio_widetag /\
  src_single_float_widetag = img_single_float_widetag /\
  src_double_float_widetag = img_double_float_widetag /\
  src_symbol_widetag = img_symbol_widetag /\ src_code_header_widetag = img_code_header_widetag /\
  src_instance_widetag = img_instance_widetag /\
  src_funcallable_instance_widetag = img_funcallable_instance_widetag /\
  src_simple_fun_widetag = img_simple_fun_widetag /\ src_closure_widetag = img_closure_widetag /\
  src_character_widetag = img_character_widetag /\
  src_unbound_marker_widetag = img_unbound_marker_widetag /\
  src_simple_array_widetag = img_simple_array_widetag /\
  src_simple_vector_widetag = img_simple_vector_widetag /\
  src_simple_base_string_widetag = img_simple_base_string_widetag /\
  src_simple_character_string_widetag = img_simple_character_string_widetag /\
  src_complex_character_string_widetag = img_complex_character_string_widetag /\
  src_reg_thread = img_thread_offset /\ src_reg_lexenv = img_lexenv_offset /\
  src_reg_nargs = img_nargs_offset /\ src_reg_nfp = img_nfp_offset /\
  src_reg_ocfp = img_ocfp_offset /\ src_reg_null = img_null_offset /\
  src_reg_csp = img_csp_offset /\ src_reg_cardtable = img_cardtable_offset /\
  src_reg_cfp = img_cfp_offset /\ src_reg_lr = img_lr_offset /\ src_reg_nsp = img_nsp_offset /\
  src_reg_tmp = img_tmp_offset /\ src_reg_r0 = img_r0_offset /\ src_reg_r1 = img_r1_offset /\
  src_reg_r2 = img_r2_offset /\ src_reg_r3 = img_r3_offset /\
  feature_sb_unicode = img_feature_sb_unicode /\ feature_sb_thread = img_feature_sb_thread /\
  feature_64_bit = img_feature_64_bit /\ feature_arm64 = 1 /\ feature_ppc64 = 0``),
 ("sbcl_layout_facts", ``
  img_n_fixnum_tag_bits = 1 /\ img_fixnum_tag_mask = 1 /\ img_n_fixnum_bits = 63 /\
  img_most_positive_fixnum = 2 ** 62 - 1 /\ img_most_negative_fixnum = ~(2 ** 62) /\
  img_lowtag_mask = (2 ** Num img_n_lowtag_bits) - 1 /\
  img_nil_value % (2 ** Num img_n_lowtag_bits) = img_list_pointer_lowtag /\
  src_list_pointer_lowtag + img_n_word_bytes = src_other_pointer_lowtag /\
  img_char_code_limit = 1114112 /\ img_cons_size = 2 /\ img_cons_car_slot = 0 /\
  img_cons_cdr_slot = 1 /\ img_double_float_value_slot = 1 /\ img_vector_data_offset = 2``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL SbclRepr.SbclRepr." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SbclRepr.SbclRepr." goals;
val _ = export_theory();
