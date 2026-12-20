open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriSbclLayoutTheory buriSbclWordTheory buriSbclA64Theory buriSbclTestsTheory;
val _ = new_theory "buriSbclValues";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["P", "op", "counter", "gname", "syms", "body", "source", "ext"];
val _ = List.app (ignore o hide) ["load","load64","load32","slot","digits","is_proc","kv","heap_rel","vector_at","loc_inj","wshape"];
val _ = type_abbrev ("mem", ``:int -> int``);

Definition load_def:
 (load (m:mem) (a:int) 0 = (0:int)) /\
 (load m a (SUC n) = m a % 256 + 256 * load m (a + 1) n)
End
Definition load64_def:
 load64 m a = load m a 8
End
Definition load32_def:
 load32 m a = load m a 4
End
Definition ptr_ok_def:
 ptr_ok t w <=> buriSbclWord$word_ok w /\ buriSbclWord$lowtag w = t /\ t < w
End
Definition slot_def:
 slot m t w i = load64 m (w - t + buriSbclLayout$img_n_word_bytes * i)
End
Definition widetag_at_def:
 widetag_at (m:mem) (t:int) (w:int) = m (w - t) % 256
End
Definition other_at_def:
 other_at m w wt <=> ptr_ok buriSbclLayout$img_other_pointer_lowtag w /\ widetag_at m buriSbclLayout$img_other_pointer_lowtag w = wt
End
Definition chars32_def:
 (chars32 (m:mem) (a:int) ([]:num list) = T) /\
 (chars32 m a (c::t) = (load32 m a = &c /\ chars32 m (a + 4) t))
End
Definition chars8_def:
 (chars8 (m:mem) (a:int) ([]:num list) = T) /\
 (chars8 m a (c::t) = (m a % 256 = &c /\ (&c:int) < 128 /\ chars8 m (a + 1) t))
End
Definition string_at_def:
 string_at m w t <=>
   buriSbclWord$fx_range (&(LENGTH t)) /\
   slot m buriSbclLayout$img_other_pointer_lowtag w buriSbclLayout$img_vector_length_slot = buriSbclWord$fx_enc (&(LENGTH t)) /\
   ((other_at m w buriSbclLayout$img_simple_character_string_widetag /\
     chars32 m (w - buriSbclLayout$img_other_pointer_lowtag + buriSbclLayout$img_n_word_bytes * buriSbclLayout$img_vector_data_offset) t) \/
    (other_at m w buriSbclLayout$img_simple_base_string_widetag /\
     chars8 m (w - buriSbclLayout$img_other_pointer_lowtag + buriSbclLayout$img_n_word_bytes * buriSbclLayout$img_vector_data_offset) t))
End
Definition digits_def:
 (digits (m:mem) (a:int) 0 = (0:int)) /\
 (digits m a (SUC k) = load64 m a + (2:int) ** 64 * digits m (a + 8) k)
End
Definition bignum_len_def:
 bignum_len m w = slot m buriSbclLayout$img_other_pointer_lowtag w 0 / ((2:int) ** Num buriSbclLayout$img_n_widetag_bits)
End
Definition bignum_value_def:
 bignum_value m w =
   let n = Num (bignum_len m w) in
   let u = digits m (w - buriSbclLayout$img_other_pointer_lowtag + buriSbclLayout$img_n_word_bytes * buriSbclLayout$img_bignum_digits_offset) n in
   let threshold = if n = 0 then (0:int) else (2:int) ** (64 * n - 1) in
   if u < threshold then u else u - (2:int) ** (64 * n)
End
Definition bignum_at_def:
 bignum_at m w z <=> other_at m w buriSbclLayout$img_bignum_widetag /\ 1 <= bignum_len m w /\ z = bignum_value m w
End
Definition double_at_def:
 double_at m w b <=> other_at m w buriSbclLayout$img_double_float_widetag /\
   slot m buriSbclLayout$img_other_pointer_lowtag w buriSbclLayout$img_double_float_value_slot = &b
End
Definition symbol_at_def:
 symbol_at m w <=> other_at m w buriSbclLayout$img_symbol_widetag
End
Definition vector_hdr_def:
 vector_hdr m w <=> other_at m w buriSbclLayout$img_simple_vector_widetag
End
Definition fun_at_def:
 fun_at m w <=> ptr_ok buriSbclLayout$img_fun_pointer_lowtag w /\
   MEM (widetag_at m buriSbclLayout$img_fun_pointer_lowtag w)
     [buriSbclLayout$img_simple_fun_widetag;buriSbclLayout$img_closure_widetag;buriSbclLayout$img_funcallable_instance_widetag]
End
Definition instance_at_def:
 instance_at m w <=> ptr_ok buriSbclLayout$img_instance_pointer_lowtag w /\
   widetag_at m buriSbclLayout$img_instance_pointer_lowtag w = buriSbclLayout$img_instance_widetag
End
Definition cons_ok_def:
 cons_ok w <=> ptr_ok buriSbclLayout$img_list_pointer_lowtag w /\ w <> buriSbclTests$nilv
End
Definition car_w_def:
 car_w m w = slot m buriSbclLayout$img_list_pointer_lowtag w buriSbclLayout$img_cons_car_slot
End
Definition cdr_w_def:
 cdr_w m w = slot m buriSbclLayout$img_list_pointer_lowtag w buriSbclLayout$img_cons_cdr_slot
End
Definition nil_layout_def:
 nil_layout m <=> car_w m buriSbclTests$nilv = buriSbclTests$nilv /\ cdr_w m buriSbclTests$nilv = buriSbclTests$nilv /\
   widetag_at m buriSbclLayout$img_other_pointer_lowtag buriSbclTests$nilv = buriSbclLayout$img_symbol_widetag
End
Definition is_proc_def:
 is_proc v = (case v of buriKLValue$VLam _ _ _ => T | buriKLValue$VFrozen _ _ => T | buriKLValue$VPartial _ _ => T | _ => F)
End

Inductive kv:
 (!m loc symw proc port cond z. buriSbclWord$fx_range z ==> kv m loc symw proc port cond (buriKLValue$VNum (buriKLSyntax$NInt z)) (buriSbclWord$fx_enc z)) /\
 (!m loc symw proc port cond z w. ~buriSbclWord$fx_range z /\ bignum_at m w z ==> kv m loc symw proc port cond (buriKLValue$VNum (buriKLSyntax$NInt z)) w) /\
 (!m loc symw proc port cond b w. double_at m w b ==> kv m loc symw proc port cond (buriKLValue$VNum (buriKLSyntax$NFloat b)) w) /\
 (!m loc symw proc port cond b w. symw (buriKLValue$bool_text b) = SOME w /\ symbol_at m w ==> kv m loc symw proc port cond (buriKLValue$VBool b) w) /\
 (!m loc symw proc port cond. kv m loc symw proc port cond buriKLValue$VNil buriSbclTests$nilv) /\
 (!m loc symw proc port cond s w. symw s = SOME w /\ symbol_at m w ==> kv m loc symw proc port cond (buriKLValue$VSym s) w) /\
 (!m loc symw proc port cond t w. string_at m w t /\ EVERY (λc. buriKLValue$scalar_ok (&c)) t ==> kv m loc symw proc port cond (buriKLValue$VStr t) w) /\
 (!m loc symw proc port cond a d w. cons_ok w /\ kv m loc symw proc port cond a (car_w m w) /\
   kv m loc symw proc port cond d (cdr_w m w) ==> kv m loc symw proc port cond (buriKLValue$VCons a d) w) /\
 (!m loc symw proc port cond l w. loc l = SOME w /\ vector_hdr m w ==> kv m loc symw proc port cond (buriKLValue$VVec l) w) /\
 (!m loc symw proc port cond v w. is_proc v /\ fun_at m w /\ proc v w ==> kv m loc symw proc port cond v w) /\
 (!m loc symw proc port cond h w. instance_at m w /\ port h w ==> kv m loc symw proc port cond (buriKLValue$VStream h) w) /\
 (!m loc symw proc port cond x w. instance_at m w /\ cond x w ==> kv m loc symw proc port cond (buriKLValue$VExn x) w)
End
Definition vector_at_def:
 vector_at m loc symw proc port cond w cells <=>
   vector_hdr m w /\ slot m buriSbclLayout$img_other_pointer_lowtag w buriSbclLayout$img_vector_length_slot = buriSbclWord$fx_enc (&(LENGTH cells)) /\
   !i v. (if i < LENGTH cells then SOME (EL i cells) else NONE) = SOME v ==>
     kv m loc symw proc port cond v (slot m buriSbclLayout$img_other_pointer_lowtag w (buriSbclLayout$img_vector_data_offset + &i))
End
Definition loc_inj_def:
 loc_inj (loc:num -> int option) <=> !l1 l2 w. loc l1 = SOME w ==> loc l2 = SOME w ==> l1 = l2
End
Definition heap_rel_def:
 heap_rel m loc symw proc port cond h <=>
   loc_inj loc /\ !l cells. (if l < LENGTH h then SOME (EL l h) else NONE) = SOME cells ==>
     ?w. loc l = SOME w /\ vector_at m loc symw proc port cond w cells
End
Definition kl_cons_def:
 kl_cons v = (case v of buriKLValue$VCons _ _ => T | _ => F)
End
Definition kl_nil_def:
 kl_nil v = (case v of buriKLValue$VNil => T | _ => F)
End
Definition kl_cl_symbol_def:
 kl_cl_symbol v = (case v of buriKLValue$VSym _ => T | buriKLValue$VBool _ => T | buriKLValue$VNil => T | _ => F)
End
Definition kl_str_def:
 kl_str v = (case v of buriKLValue$VStr _ => T | _ => F)
End
Definition kl_num_def:
 kl_num v = (case v of buriKLValue$VNum _ => T | _ => F)
End
Definition kl_int_def:
 kl_int v = (case v of buriKLValue$VNum (buriKLSyntax$NInt _) => T | _ => F)
End
Definition kl_fixnum_def:
 kl_fixnum v = (case v of buriKLValue$VNum (buriKLSyntax$NInt z) => buriSbclWord$fx_rangeb z | _ => F)
End
Definition kl_array_def:
 kl_array v = (case v of buriKLValue$VStr _ => T | buriKLValue$VVec _ => T | _ => F)
End

Inductive wshape:
 (!m:mem. !z. wshape m (buriSbclWord$fx_enc z)) /\
 (!m w wt. other_at m w wt /\ MEM wt [17;29;45;137;225;229] ==> wshape m w) /\
 (!m w. cons_ok w ==> wshape m w) /\
 (!m. wshape m buriSbclTests$nilv) /\
 (!m w. ptr_ok 11 w ==> wshape m w) /\
 (!m w. ptr_ok 3 w ==> wshape m w)
End

val goals = [
("sbcl_object_layout", ``buriSbclLayout$img_instance_pointer_lowtag = 3 /\ buriSbclLayout$img_list_pointer_lowtag = 7 /\ buriSbclLayout$img_fun_pointer_lowtag = 11 /\
     buriSbclLayout$img_other_pointer_lowtag = 15 /\ buriSbclLayout$img_bignum_widetag = 17 /\ buriSbclLayout$img_double_float_widetag = 29 /\
     buriSbclLayout$img_symbol_widetag = 45 /\ buriSbclLayout$img_simple_vector_widetag = 137 /\ buriSbclLayout$img_simple_base_string_widetag = 225 /\
     buriSbclLayout$img_simple_character_string_widetag = 229 /\ buriSbclLayout$img_instance_widetag = 57 /\ buriSbclLayout$img_simple_fun_widetag = 65 /\
     buriSbclLayout$img_closure_widetag = 69 /\ buriSbclLayout$img_funcallable_instance_widetag = 61 /\ buriSbclLayout$img_character_widetag = 81 /\
     buriSbclLayout$img_single_float_widetag = 25 /\ buriSbclLayout$img_cons_car_slot = 0 /\ buriSbclLayout$img_cons_cdr_slot = 1 /\
     buriSbclLayout$img_vector_length_slot = 1 /\ buriSbclLayout$img_vector_data_offset = 2 /\ buriSbclLayout$img_double_float_value_slot = 1 /\
     buriSbclLayout$img_bignum_digits_offset = 1 /\ buriSbclLayout$img_n_word_bytes = 8 /\ buriSbclLayout$img_n_widetag_bits = 8 /\
     buriSbclTests$nilv = buriSbclLayout$img_nil_value /\ buriSbclLayout$src_symbol_widetag = buriSbclLayout$img_symbol_widetag``),
 ("ptr_word", ``!t w. ptr_ok t w ==> 0 <= w /\ w < (2:int) ** 64``),
 ("lowtag_land", ``!w. buriSbclWord$lowtag w = int_bitwise$int_and w 15``),
 ("odd_lowtag_bit0", ``!w. buriSbclA64$testbit (buriSbclWord$lowtag w) 0 = T ==> buriSbclA64$testbit w 0 = T``),
 ("ptr_odd", ``!t w. ptr_ok t w ==> MEM t [3; 7; 11; 15] ==> buriSbclA64$testbit w 0 = T``),
 ("trunc32_lowtag", ``!w. buriSbclA64$trunc 32 w % 16 = buriSbclWord$lowtag w``),
 ("ptr_not_single", ``!t w. ptr_ok t w ==> MEM t [3; 7; 11; 15] ==> (buriSbclA64$trunc 32 w = 25) = F``),
 ("hdr_other", ``!m' w. ptr_ok buriSbclLayout$img_other_pointer_lowtag w ==> buriSbclTests$hdr m' w = widetag_at m' buriSbclLayout$img_other_pointer_lowtag w``),
 ("nilv_lowtag", ``buriSbclWord$lowtag buriSbclTests$nilv = buriSbclLayout$img_list_pointer_lowtag``),
 ("ptr_ne_nil", ``!t w. ptr_ok t w ==> t <> buriSbclLayout$img_list_pointer_lowtag ==> w <> buriSbclTests$nilv``),
 ("lowtag_eqb", ``!t w. ptr_ok t w ==> (int_bitwise$int_and w 15 = 15) = (t = 15) /\ (int_bitwise$int_and w 15 = 7) = (t = 7)``),
 ("nil_dual", ``!m. nil_layout m ==>
     buriSbclWord$lowtag buriSbclTests$nilv = buriSbclLayout$img_list_pointer_lowtag /\ buriSbclWord$lowtag (buriSbclTests$nilv - 8) = buriSbclLayout$img_other_pointer_lowtag /\
     car_w m buriSbclTests$nilv = buriSbclTests$nilv /\ cdr_w m buriSbclTests$nilv = buriSbclTests$nilv /\ buriSbclTests$hdr m buriSbclTests$nilv = buriSbclLayout$img_symbol_widetag /\
     buriSbclTests$t_consp buriSbclTests$nilv = F /\ buriSbclTests$t_symbolp m buriSbclTests$nilv = T /\ buriSbclTests$t_null buriSbclTests$nilv = T /\
     ((int_bitwise$int_and buriSbclTests$nilv 15 = 15) /\ (buriSbclTests$hdr m buriSbclTests$nilv = buriSbclLayout$img_symbol_widetag)) = F``),
 ("string_other", ``!m w t. string_at m w t ==>
     ?wt. other_at m w wt /\ (wt = 225 \/ wt = 229)``),
 ("chars32_functional", ``!m a t1 t2. chars32 m a t1 ==> chars32 m a t2 ==> LENGTH t1 = LENGTH t2 ==> t1 = t2``),
 ("chars8_functional", ``!m a t1 t2. chars8 m a t1 ==> chars8 m a t2 ==> LENGTH t1 = LENGTH t2 ==> t1 = t2``),
 ("string_at_functional", ``!m w t1 t2. string_at m w t1 ==> string_at m w t2 ==> t1 = t2``),
("kv_shape", ``!m loc symw proc port cond v w. kv m loc symw proc port cond v w ==> wshape m w``),
 ("fx_tests", ``!m z.
   t_consp (fx_enc z) = F /\
   t_null (fx_enc z) = F /\
   t_fixnump (fx_enc z) = T /\
   t_integerp m (fx_enc z) = T /\
   t_numberp m (fx_enc z) = T /\
   t_stringp m (fx_enc z) = F /\
   t_arrayp m (fx_enc z) = F /\
   t_symbolp m (fx_enc z) = F``),
 ("nil_tests", ``!m.
   t_consp nilv = F /\
   t_null nilv = T /\
   t_fixnump nilv = F /\
   t_integerp m nilv = F /\
   t_numberp m nilv = F /\
   t_stringp m nilv = F /\
   t_arrayp m nilv = F /\
   t_symbolp m nilv = T``),
 ("ptr_tests", ``!m t w. ptr_ok t w ==> MEM t [3;11] ==>
   t_consp w = F /\
   t_null w = F /\
   t_fixnump w = F /\
   t_integerp m w = F /\
   t_numberp m w = F /\
   t_stringp m w = F /\
   t_arrayp m w = F /\
   t_symbolp m w = F``),
 ("other_tests_lemma", ``!m w wt. other_at m w wt ==>
   t_consp w = F /\
   t_null w = F /\
   t_fixnump w = F /\
   t_integerp m w = (wt = 17) /\
   t_numberp m w = (wt <= 41) /\
   t_stringp m w = (225 <= wt /\ wt <= 237) /\
   t_arrayp m w = (129 <= wt) /\
   t_symbolp m w = (wt = 45)``),
 ("cons_tests", ``!m w. cons_ok w ==>
   t_consp w = T /\
   t_null w = F /\
   t_fixnump w = F /\
   t_integerp m w = F /\
   t_numberp m w = F /\
   t_stringp m w = F /\
   t_arrayp m w = F /\
   t_symbolp m w = F``),
 ("kl_tests", ``!m loc symw proc port cond v w. kv m loc symw proc port cond v w ==>
   t_consp w = kl_cons v /\
   t_null w = kl_nil v /\
   t_fixnump w = kl_fixnum v /\
   t_integerp m w = kl_int v /\
   t_numberp m w = kl_num v /\
   t_stringp m w = kl_str v /\
   t_arrayp m w = kl_array v /\
   t_symbolp m w = kl_cl_symbol v``),
 ("kl_bool_symbol_collision", ``!m loc symw proc port cond b w.
   kv m loc symw proc port cond (VBool b) w ==>
   kv m loc symw proc port cond (VSym (bool_text b)) w``),
 ("kl_false_is_cl_true", ``!m loc symw proc port cond w.
   kv m loc symw proc port cond (VBool F) w ==> t_null w = F /\ w <> nilv``),
 ("immediate_pointer_disjoint", ``!m loc symw proc port cond v w.
   kv m loc symw proc port cond v w ==>
   (int_bit 0 w = F <=> ?z. v = VNum (NInt z) /\ fx_range z /\ w = fx_enc z)``),
 ("car_cdr_repr", ``!m loc symw proc port cond a d w.
   kv m loc symw proc port cond (VCons a d) w ==>
   cons_ok w /\ kv m loc symw proc port cond a (car_w m w) /\
   kv m loc symw proc port cond d (cdr_w m w) /\
   (w - img_list_pointer_lowtag + 8 * img_cons_car_slot) % 8 = 0 /\
   (w - img_list_pointer_lowtag + 8 * img_cons_cdr_slot) % 8 = 0``),
 ("vector_ref_repr", ``!m loc symw proc port cond h l w cells i v.
   heap_rel m loc symw proc port cond h ==>
   kv m loc symw proc port cond (VVec l) w ==>
   oEL l h = SOME cells ==> oEL i cells = SOME v ==>
   kv m loc symw proc port cond v (slot m img_other_pointer_lowtag w (img_vector_data_offset + &i)) /\
   slot m img_other_pointer_lowtag w img_vector_length_slot = fx_enc (&(LENGTH cells))``),
 ("kl_machine_tests", ``!m loc symw proc port cond v w s.
   kv m loc symw proc port cond v w ==> regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
   yields m w_consp s (kl_cons v) /\ yields m w_null s (kl_nil v) /\ yields m w_not s (kl_nil v) /\
   yields m w_symbolp s (kl_cl_symbol v) /\ yields m w_stringp s (kl_str v) /\
   yields m w_numberp s (kl_num v) /\ yields m w_integerp s (kl_int v) /\
   yields m w_typep_fixnum s (kl_fixnum v) /\ yields m w_arrayp s (kl_array v)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL SbclValues.SbclValues." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SbclValues.SbclValues." goals;
val _ = export_theory();
