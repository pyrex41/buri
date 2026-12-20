open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
 integerTheory intLib int_bitwiseTheory buriObservationTheory buriKLSyntaxTheory
 buriKLValueTheory buriKLPrimitivesTheory buriChezLayoutTheory buriChezWordTheory;
val _ = new_theory "buriChezRepr";
val _ = type_abbrev ("mem", ``:int -> int``);
Definition load_def:
 (load (m:mem) a 0 = (0:int)) /\
 (load m a (SUC n) = m a % 256 + 256 * load m (a + 1) n)
End
Definition load64_def:
 load64 m a =
  (load m a 8)
End
Definition load32_def:
 load32 m a =
  (load m a 4)
End
Definition untag_def:
 untag t w =
  (w + typemod - t)
End
Definition ptag_def:
 ptag w =
  (int_and w (typemod - 1))
End
Definition ptr_ok_def:
 ptr_ok t w =
  (word_ok w /\ 0 < untag t w /\ untag t w % byte_alignment = 0)
End
Definition chars_at_def:
 (chars_at m a ([]:num list) <=> T) /\
 (chars_at m a (c::t) <=>
   load32 m a = &c * char_factor + type_char /\ scalar_ok (&c) /\
   chars_at m (a + string_char_bytes) t)
End
Definition bigits_def:
 (bigits m a 0 = (0:int)) /\
 (bigits m a (SUC k) =
   load32 m a * 2 ** Num (bigit_bits * &k) + bigits m (a + bigit_bytes) k)
End
Definition string_at_def:
 string_at m w t =
  (ptr_ok type_typed_object w /\
  int_and (load64 m (w + string_type_disp)) mask_string = type_string /\
  ((load64 m (w + string_type_disp)) / 2 ** Num string_length_offset) = &(LENGTH t) /\
  chars_at m (w + string_data_disp) t)
End
Definition bignum_value_def:
 bignum_value m w =
  (let h = load64 m (w + bignum_type_disp) in
  let mag = bigits m (w + bignum_data_disp) (Num (h / 2 ** Num bignum_length_offset)) in
  if int_bit (Num bignum_sign_offset) h then ~mag else mag)
End
Definition bignum_at_def:
 bignum_at m w z =
  (ptr_ok type_typed_object w /\
  int_and (load64 m (w + bignum_type_disp)) mask_bignum = type_bignum /\ z = bignum_value m w)
End
Definition flonum_at_def:
 flonum_at m w (b:num) =
  (ptr_ok type_flonum w /\ load64 m (w + flonum_data_disp) = &b)
End
Definition symbol_at_def:
 symbol_at m w s =
  (ptr_ok type_symbol w /\ string_at m (load64 m (w + symbol_name_disp)) s)
End
Definition code_at_def:
 code_at m c =
  (ptr_ok type_typed_object c /\ int_and (load64 m (c + code_type_disp)) mask_code = type_code)
End
Definition closure_at_def:
 closure_at m w =
  (ptr_ok type_closure w /\ code_at m (load64 m (w + closure_code_disp) - code_data_disp))
End
Definition vector_hdr_def:
 vector_hdr m w =
  (ptr_ok type_typed_object w /\ int_and (load64 m (w + vector_type_disp)) mask_vector = type_vector)
End
Definition port_at_def:
 port_at m w =
  (ptr_ok type_typed_object w /\ int_and (load64 m (w + port_type_disp)) mask_port = type_port)
End
Definition record_at_def:
 record_at m w =
  (ptr_ok type_typed_object w /\ int_and (load64 m (w + record_type_disp)) mask_record = type_record)
End
Definition is_proc_def:
 is_proc v =
  (case v of VLam _ _ _ => T | VFrozen _ _ => T | VPartial _ _ => T | _ => F)
End
Inductive rv:
 (!m loc proc port cond z. fx_range z ==> rv m loc proc port cond (VNum (NInt z)) (fx_enc z)) /\
 (!m loc proc port cond z w. ~ fx_range z /\ bignum_at m w z ==> rv m loc proc port cond (VNum (NInt z)) w) /\
 (!m loc proc port cond b w. flonum_at m w b ==> rv m loc proc port cond (VNum (NFloat b)) w) /\
 (!m loc proc port cond. rv m loc proc port cond (VBool T) strue) /\
 (!m loc proc port cond. rv m loc proc port cond (VBool F) sfalse) /\
 (!m loc proc port cond. rv m loc proc port cond VNil snil) /\
 (!m loc proc port cond s w. symbol_at m w s ==> rv m loc proc port cond (VSym s) w) /\
 (!m loc proc port cond t w. string_at m w t ==> rv m loc proc port cond (VStr t) w) /\
 (!m loc proc port cond a d w. ptr_ok type_pair w /\
     rv m loc proc port cond a (load64 m (w + pair_car_disp)) /\ rv m loc proc port cond d (load64 m (w + pair_cdr_disp)) ==> rv m loc proc port cond (VCons a d) w) /\
 (!m loc proc port cond l w. loc l = SOME w /\ vector_hdr m w ==> rv m loc proc port cond (VVec l) w) /\
 (!m loc proc port cond v w. is_proc v /\ closure_at m w /\ proc v w ==> rv m loc proc port cond v w) /\
 (!m loc proc port cond h w. port_at m w /\ port h w ==> rv m loc proc port cond (VStream h) w) /\
 (!m loc proc port cond x w. record_at m w /\ cond x w ==> rv m loc proc port cond (VExn x) w)
End
Definition vector_at_def:
 vector_at m loc proc port cond w cells =
  (vector_hdr m w /\
  ((load64 m (w + vector_type_disp)) / 2 ** Num vector_length_offset) = &(LENGTH cells) /\
  !i v. nth_opt cells i = SOME v ==>
    rv m loc proc port cond v (load64 m (w + vector_data_disp + ptr_bytes * &i)))
End
Definition loc_inj_def:
 loc_inj (loc:num -> int option) =
  (!l1 l2 w. loc l1 = SOME w ==> loc l2 = SOME w ==> l1 = l2)
End
Definition heap_rel_def:
 heap_rel m loc proc port cond h =
  (loc_inj loc /\ !l cells. nth_opt h l = SOME cells ==> ?w. loc l = SOME w /\ vector_at m loc proc port cond w cells)
End
Datatype:
 kind = KFix | KBig | KFlo | KBool | KNil | KSym | KStr | KPair | KVec | KProc
      | KStream | KExn | KOther
End
Definition vkind_def:
 vkind v =
  (case v of VNum (NInt z) => if fx_rangeb z then KFix else KBig
 | VNum (NFloat _) => KFlo | VBool _ => KBool | VNil => KNil | VSym _ => KSym | VStr _ => KStr
 | VCons _ _ => KPair | VVec _ => KVec | VLam _ _ _ => KProc | VFrozen _ _ => KProc | VPartial _ _ => KProc
 | VStream _ => KStream | VExn _ => KExn)
End
Definition classify_def:
 classify m w =
  (let t = ptag w in
  if t = type_fixnum then KFix
  else if t = type_pair then KPair
  else if t = type_flonum then KFlo
  else if t = type_symbol then KSym
  else if t = type_closure then KProc
  else if t = type_immediate then
    (if w = snil then KNil else if (w = strue) \/ (w = sfalse) then KBool else KOther)
  else if t = type_typed_object then
    (let h = load64 m (w + 1) in
     if int_and h mask_vector = type_vector then KVec
     else if int_and h mask_string = type_string then KStr
     else if int_and h mask_record = type_record then KExn
     else if int_and h mask_bignum = type_bignum then KBig
     else if int_and h mask_port = type_port then KStream
     else KOther)
  else KOther)
End
Definition fo_def:
 (fo (VCons a d) <=> fo a /\ fo d) /\
 (fo (VLam x e r) <=> F) /\ (fo (VFrozen e r) <=> F) /\
 (fo (VPartial x vs) <=> F) /\ (fo (VStream h) <=> F) /\
 (fo (VExn x) <=> F) /\ (fo _ <=> T)
End

val goals = [
 ("chez_sources_agree", ``cm_type_pair = type_pair /\ cm_type_flonum = type_flonum /\ cm_type_symbol = type_symbol /\
  cm_type_closure = type_closure /\ cm_type_immediate = type_immediate /\
  cm_type_typed_object = type_typed_object /\ cm_type_boolean = type_boolean /\
  cm_sfalse = sfalse /\ cm_strue = strue /\ cm_type_char = type_char /\ cm_sunbound = sunbound /\
  cm_snil = snil /\ cm_seof = seof /\ cm_svoid = svoid /\ cm_sbwp = sbwp /\
  cm_type_string = type_string /\ cm_type_bignum = type_bignum /\
  cm_type_positive_bignum = type_positive_bignum /\ cm_type_negative_bignum = type_negative_bignum /\
  cm_type_code = type_code /\ cm_type_port = type_port /\ cm_type_record = type_record /\
  cm_string_char_bits = string_char_bits /\ cm_string_char_bytes = string_char_bytes /\
  cm_string_length_offset = string_length_offset /\ cm_bignum_sign_offset = bignum_sign_offset /\
  cm_bignum_length_offset = bignum_length_offset /\ cm_bigit_bits = bigit_bits /\
  cm_char_data_offset = char_data_offset /\ char_factor = 2 ** Num char_data_offset /\
  c_TYPE_is_minus_typemod = 1 /\ machine_type = machine_type_tarm64le /\
  def_machine_tarm64le = 1 /\ def_pthreads = 1 /\ def_little_endian = 1 /\
  byte_alignment = 2 * ptr_bytes /\ ptr_bytes = 8``),
 ("chez_register_layout", ``reg_tc = 19 /\ reg_sfp = 20 /\ reg_ap = 21 /\ reg_trap = 22 /\ reg_ac0 = 23 /\ reg_xp = 24 /\
  reg_ts = 8 /\ reg_td = 25 /\ reg_cp = 26 /\ reg_jmptmp = 10 /\ reg_lr = 30 /\ reg_sp = 31 /\
  reg_arg1 = 0 /\ reg_arg2 = 1 /\ reg_arg3 = 2 /\ def_asm_arg_reg_cnt = 3 /\
  reg_extra_count = def_asm_arg_reg_max``),
 ("chez_object_layout", ``typemod = 8 /\ byte_alignment = 16 /\ type_pair = 1 /\ type_flonum = 2 /\ type_symbol = 3 /\
  type_closure = 5 /\ type_immediate = 6 /\ type_typed_object = 7 /\
  strue = 14 /\ sfalse = 6 /\ snil = 38 /\ svoid = 46 /\ sunbound = 30 /\ seof = 54 /\
  sbwp = 78 /\ black_hole = 70 /\ forward_marker = 62 /\ type_char = 22 /\ char_factor = 256 /\
  pair_car_disp = 7 /\ pair_cdr_disp = 15 /\
  string_type_disp = 1 /\ vector_type_disp = 1 /\ bignum_type_disp = 1 /\ record_type_disp = 1 /\
  port_type_disp = 1 /\ code_type_disp = 1 /\
  mask_string = 7 /\ type_string = 2 /\ mask_vector = 7 /\ type_vector = 0 /\
  mask_bignum = 31 /\ type_bignum = 6 /\ mask_record = 7 /\ type_record = 7 /\
  mask_port = 255 /\ type_port = 222 /\ mask_code = 255 /\ type_code = 190 /\
  string_data_disp = 9 /\ vector_data_disp = 9 /\ bignum_data_disp = 9 /\ flonum_data_disp = 6 /\
  symbol_name_disp = 29 /\ closure_code_disp = 3 /\ closure_data_disp = 11 /\ code_data_disp = 65 /\
  string_length_offset = 4 /\ vector_length_offset = 4 /\ bignum_length_offset = 6 /\
  bignum_sign_offset = 5 /\ bigit_bits = 32 /\ bigit_bytes = 4 /\ string_char_bytes = 4``),
 ("ptr_tag", ``!t w. ptr_ok t w ==> 0 <= t /\ t < typemod ==> ptag w = t``),
 ("field_aligned", ``!t w disp. ptr_ok t w ==>
  (disp + t - typemod) % ptr_bytes = 0 ==> (w + disp) % ptr_bytes = 0``),
 ("chez_fields_aligned", ``(pair_car_disp + type_pair - typemod) % ptr_bytes = 0 /\
  (pair_cdr_disp + type_pair - typemod) % ptr_bytes = 0 /\
  (string_type_disp + type_typed_object - typemod) % ptr_bytes = 0 /\
  (string_data_disp + type_typed_object - typemod) % ptr_bytes = 0 /\
  (vector_data_disp + type_typed_object - typemod) % ptr_bytes = 0 /\
  (bignum_data_disp + type_typed_object - typemod) % ptr_bytes = 0 /\
  (flonum_data_disp + type_flonum - typemod) % ptr_bytes = 0 /\
  (symbol_name_disp + type_symbol - typemod) % ptr_bytes = 0 /\
  (closure_code_disp + type_closure - typemod) % ptr_bytes = 0 /\
  (closure_data_disp + type_closure - typemod) % ptr_bytes = 0 /\
  (code_data_disp + type_typed_object - typemod) % byte_alignment = 0``),
 ("land_sub", ``!h m1 m2 t1. int_and h m1 = t1 ==> int_and m1 m2 = m2 ==> int_and h m2 = int_and t1 m2``),
 ("ptr_ptag", ``!t w. ptr_ok t w ==> 0 <= t /\ t < typemod ==> ptag w = t``),
 ("fix_ptag", ``!z. ptag (fx_enc z) = type_fixnum``),
 ("rv_classify", ``!m loc proc port cond. !v w. rv m loc proc port cond v w ==> classify m w = vkind v``),
 ("rv_kind_unique", ``!m loc proc port cond. !v1 v2 w. rv m loc proc port cond v1 w ==> rv m loc proc port cond v2 w ==> vkind v1 = vkind v2``),
 ("non_values_unrepresented", ``!m loc proc port cond. !v.
  ~ rv m loc proc port cond v svoid /\ ~ rv m loc proc port cond v sunbound /\ ~ rv m loc proc port cond v seof /\ ~ rv m loc proc port cond v sbwp /\ ~ rv m loc proc port cond v black_hole /\
  ~ rv m loc proc port cond v forward_marker``),
 ("immediate_pointer_disjoint", ``!t w. ptr_ok t w ==>
  MEM t [type_pair; type_flonum; type_symbol; type_closure; type_typed_object] ==>
  ptag w <> type_immediate /\ ptag w <> type_fixnum /\
  w <> strue /\ w <> sfalse /\ w <> snil /\ (!z. w <> fx_enc z)``),
 ("chars_at_functional", ``!m. !a t1 t2. chars_at m a t1 ==> chars_at m a t2 ==>
  LENGTH t1 = LENGTH t2 ==> t1 = t2``),
 ("string_at_functional", ``!m. !w t1 t2. string_at m w t1 ==> string_at m w t2 ==> t1 = t2``),
 ("fx_rangeb_false", ``!z. ~ fx_range z ==> fx_rangeb z = F``),
 ("rv_functional", ``!m loc proc port cond. loc_inj loc ==> !v1 w. rv m loc proc port cond v1 w ==> fo v1 ==> !v2. rv m loc proc port cond v2 w ==> v1 = v2``),
 ("car_cdr_repr", ``!m loc proc port cond. !a d w. rv m loc proc port cond (VCons a d) w ==>
  ptr_ok type_pair w /\ rv m loc proc port cond a (load64 m (w + pair_car_disp)) /\ rv m loc proc port cond d (load64 m (w + pair_cdr_disp)) /\
  (w + pair_car_disp) % ptr_bytes = 0 /\ (w + pair_cdr_disp) % ptr_bytes = 0``),
 ("chars_at_nth", ``!m. !t a i c. chars_at m a t ==> nth_opt t i = SOME c ==>
  load32 m (a + string_char_bytes * &i) = &c * char_factor + type_char /\
  ((load32 m (a + string_char_bytes * &i)) / 2 ** Num char_data_offset) = &c``),
 ("string_ref_repr", ``!m loc proc port cond. !t w i c. rv m loc proc port cond (VStr t) w ==> nth_opt t i = SOME c ==>
  ((load32 m (w + string_data_disp + string_char_bytes * &i)) / 2 ** Num char_data_offset) = &c``),
 ("string_length_repr", ``!m loc proc port cond. !t w. rv m loc proc port cond (VStr t) w ==>
  ((load64 m (w + string_type_disp)) / 2 ** Num string_length_offset) = &(LENGTH t)``),
 ("vector_ref_repr", ``!m loc proc port cond. !h l w cells i v. heap_rel m loc proc port cond h ==> rv m loc proc port cond (VVec l) w ==>
  nth_opt h l = SOME cells ==> nth_opt cells i = SOME v ==>
  rv m loc proc port cond v (load64 m (w + vector_data_disp + ptr_bytes * &i)) /\
  ((load64 m (w + vector_type_disp)) / 2 ** Num vector_length_offset) = &(LENGTH cells)``),
 ("heap_rel_vec", ``!m loc proc port cond. !h l. heap_rel m loc proc port cond h ==> (l < LENGTH h) ==> ?w. rv m loc proc port cond (VVec l) w``),
 ("shen_int_tag_test", ``!m loc proc port cond. !x y a b. rv m loc proc port cond (VNum (NInt x)) a ==> rv m loc proc port cond (VNum (NInt y)) b ==>
  (int_and (int_or a b) mask_fixnum = 0 <=> fx_range x /\ fx_range y)``),
 ("rv_fix_word", ``!m loc proc port cond. !z w. rv m loc proc port cond (VNum (NInt z)) w ==> fx_range z ==> w = fx_enc z``),
 ("shen_int_add_fast_path", ``!m loc proc port cond. !x y a b.
  rv m loc proc port cond (VNum (NInt x)) a ==> rv m loc proc port cond (VNum (NInt y)) b ==> int_and (int_or a b) mask_fixnum = 0 ==>
  a = fx_enc x /\ b = fx_enc y /\
  (~half <= swrap a + swrap b /\ swrap a + swrap b < half <=> fx_range (x + y)) /\
  (fx_range (x + y) ==> rv m loc proc port cond (VNum (NInt (x + y))) (wrap (a + b)))``),
 ("chez_sample_agrees", ``sample_machine_type_tarm64le = 1 /\ sample_fixnum_width = fixnum_bits /\
  sample_most_positive_fixnum = most_positive_fixnum /\
  sample_most_negative_fixnum = most_negative_fixnum /\
  sample_pair_car_word = fx_enc 1 /\ sample_pair_cdr_word = fx_enc (~2) /\
  sample_vector_header = (5 * 2 ** Num vector_length_offset) + type_mutable_vector /\
  sample_vector_elt0_true = strue /\ sample_vector_elt1_false = sfalse /\
  sample_vector_elt2_nil = snil /\ sample_vector_elt3_void = svoid /\
  sample_vector_elt4_fixnum5 = fx_enc 5 /\
  sample_string_header = (2 * 2 ** Num string_length_offset) + type_mutable_string /\
  sample_string_char0 = 97 * char_factor + type_char /\
  sample_string_char1 = 955 * char_factor + type_char /\
  sample_bignum_header = (3 * 2 ** Num bignum_length_offset) + type_positive_bignum /\
  sample_bignum_bigit0 * 2 ** Num (2 * bigit_bits) + sample_bignum_bigit1 * 2 ** Num bigit_bits
    + sample_bignum_bigit2 = 2 ** 70 /\
  sample_flonum_bits = 4609434218613702656 /\
  sample_symbol_name_is_string = 1 /\ sample_closure_code_is_code = 1 /\
  sample_closure_free0 = fx_enc 1 /\
  sample_closure_entry_minus_code = code_data_disp /\
  sample_closure_entry_mod16 = (code_data_disp + type_typed_object - typemod) % byte_alignment /\
  sample_pair_ptr_mod16 = (type_pair - typemod) % byte_alignment /\
  sample_flonum_ptr_mod16 = (type_flonum - typemod) % byte_alignment /\
  sample_symbol_ptr_mod16 = (type_symbol - typemod) % byte_alignment /\
  sample_closure_ptr_mod16 = (type_closure - typemod) % byte_alignment /\
  sample_string_ptr_mod16 = (type_typed_object - typemod) % byte_alignment /\
  sample_vector_ptr_mod16 = (type_typed_object - typemod) % byte_alignment /\
  sample_bignum_ptr_mod16 = (type_typed_object - typemod) % byte_alignment``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ChezRepr.ChezRepr." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezRepr.ChezRepr." goals;
val _ = export_theory();

