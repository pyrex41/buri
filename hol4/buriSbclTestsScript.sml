open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory int_bitwiseTheory logrootTheory
     buriSbclA64Theory buriSbclLayoutTheory buriSbclTypeTestsTheory;

val _ = new_theory "buriSbclTests";
Definition window_def:
 window (ws:int list) i j = TAKE (j - i) (DROP i ws)
End
Definition nilv_def:
 nilv =
  img_nil_value
End
Definition tv_def:
 tv =
  nilv + 56
End
Definition hdr_def:
 hdr (m:int -> int) w = m (trunc 64 (w - 15)) % 256
End
Definition w_eq_def:
 w_eq =
  window code_eq 7 10
End
Definition w_typep_fixnum_def:
 w_typep_fixnum =
  window code_typep_fixnum 7 10
End
Definition w_integerp_def:
 w_integerp =
  window code_integerp 7 17
End
Definition w_numberp_def:
 w_numberp =
  window code_numberp 7 19
End
Definition w_consp_def:
 w_consp =
  window code_consp 7 12
End
Definition w_stringp_def:
 w_stringp =
  window code_stringp 7 17
End
Definition w_arrayp_def:
 w_arrayp =
  window code_arrayp 7 16
End
Definition w_symbolp_def:
 w_symbolp =
  window code_symbolp 7 18
End
Definition w_not_def:
 w_not =
  window code_not 7 10
End
Definition w_null_def:
 w_null =
  window code_null 7 10
End
Definition t_eq_def:
 t_eq (x:int) (y:int) = (x = y)
End
Definition t_fixnump_def:
 t_fixnump w =
  (~(testbit w 0))
End
Definition t_integerp_def:
 t_integerp m w =
  (~(testbit w 0) \/ ((int_and w 15 = 15) /\ (hdr m w = 17)))
End
Definition t_numberp_def:
 t_numberp m w =
  (~(testbit w 0) \/ (trunc 32 w = 25) \/ ((int_and w 15 = 15) /\ (hdr m w <= 41)))
End
Definition t_consp_def:
 t_consp w =
  ((int_and w 15 = 7) /\ ~(w = nilv))
End
Definition t_stringp_def:
 t_stringp m w =
  ((int_and w 15 = 15) /\ ((225 <= hdr m w) /\ (hdr m w <= 237)))
End
Definition t_arrayp_def:
 t_arrayp m w =
  ((int_and w 15 = 15) /\ (129 <= hdr m w))
End
Definition t_symbolp_def:
 t_symbolp m w =
  ((w = nilv) \/ ((int_and w 15 = 15) /\ (hdr m w = 45)))
End
Definition t_null_def:
 t_null w =
  (w = nilv)
End
Definition yields_def:
 yields m ws s (b:bool) =
  ?s'. run_words (SUC (LENGTH ws)) m ws s = SOME s' /\ s'.regs 10 = (if b then tv else nilv)
End
Definition xep_def:
 xep n r off =
  [SOME (IStrX 30 29 8); SOME (IAddSubImm T T T 31 23 (2 * n)); SOME (IBcond CNE off);
   SOME (IAddSubImm T F F 27 29 24); SOME (ILogReg T 1 r 31 10);
   SOME (ILdrX 10 21 16); SOME (IStrX 10 29 16)]
End
Definition epi_def:
 epi =
  [SOME (ILogReg T 1 27 31 29); SOME (IAddSubImm T T T 31 26 0);
   SOME (ILdpX 29 30 29 0); SOME (IRet 30); NONE]
End
Definition is_br30_def:
 is_br30 w =
  ((fld w 10 22 = 3508160) /\ (fld w 0 5 = 0) /\ (fld w 5 5 = 30))
End
Definition tail_calls_def:
 tail_calls ws =
  (EXISTS is_br30 ws /\ ~EXISTS (\w. case decode w of SOME (IRet _) => T | _ => F) ws)
End
Definition header_widetags_def:
 header_widetags = GENLIST (\k. (17:int) + 4 * &k) 60
End
Definition agrees_def:
 agrees (test:int -> bool) (codes:int list) =
  EVERY (\h. test h = MEM h codes) header_widetags
End
val goals = [
 ("sbcl_capture_consts", ``cap_nil_value = img_nil_value /\ cap_t_address = tv /\ nilv % 16 = img_list_pointer_lowtag /\
  tv % 16 = img_other_pointer_lowtag /\ src_reg_null = 26 /\ src_reg_r0 = 10 /\ src_reg_r1 = 11 /\
  src_reg_r2 = 12 /\ src_reg_lr = 30 /\ src_reg_cfp = 29 /\ src_reg_csp = 27 /\ src_reg_thread = 21 /\
  src_reg_nargs = 23 /\ src_arg_reg0_is_r0 = 1 /\ src_arg_reg1_is_r1 = 1``),
 ("frame_ground", ``TAKE 7 (MAP decode code_eq) = xep 2 12 12 /\ DROP 10 (MAP decode code_eq) = epi /\
  TAKE 7 (MAP decode code_typep_fixnum) = xep 1 11 12 /\ DROP 10 (MAP decode code_typep_fixnum) = epi /\
  TAKE 7 (MAP decode code_integerp) = xep 1 11 19 /\ DROP 17 (MAP decode code_integerp) = epi /\
  TAKE 7 (MAP decode code_numberp) = xep 1 11 21 /\ DROP 19 (MAP decode code_numberp) = epi /\
  TAKE 7 (MAP decode code_consp) = xep 1 11 14 /\ DROP 12 (MAP decode code_consp) = epi /\
  TAKE 7 (MAP decode code_stringp) = xep 1 11 19 /\ DROP 17 (MAP decode code_stringp) = epi /\
  TAKE 7 (MAP decode code_arrayp) = xep 1 11 18 /\ DROP 16 (MAP decode code_arrayp) = epi /\
  TAKE 7 (MAP decode code_symbolp) = xep 1 11 20 /\ DROP 18 (MAP decode code_symbolp) = epi /\
  TAKE 7 (MAP decode code_not) = xep 1 11 12 /\ DROP 10 (MAP decode code_not) = epi /\
  TAKE 7 (MAP decode code_null) = xep 1 11 12 /\ DROP 10 (MAP decode code_null) = epi``),
 ("full_calls", ``tail_calls code_string_eq = T /\ tail_calls code_equal = T /\ tail_calls code_eql = T /\
  tail_calls code_num_eq = T /\
  tail_calls code_consp = F /\ tail_calls code_eq = F /\ tail_calls code_symbolp = F``),
 ("sbcl_source_flags", ``srcflag_consp_vop = 1 /\ srcflag_symbolp_vop_nil_first = 1 /\ srcflag_fixnump_vop = 1 /\
  srcflag_test_fixnum_tbz = 1 /\ srcflag_if_eq_translate_eq = 1 /\ srcflag_if_eq_cmp = 1 /\
  srcflag_nil_symbol_header_widetag = 1 /\ srcflag_nil_car_is_nil = 1 /\ srcflag_nil_cdr_is_nil = 1 /\
  srcflag_nil_val_offset = 1 /\ srcflag_fixnum_lowtags_even = 1 /\ srcflag_other_pointer_vops_symbolp = 1 /\
  tv_integerp_fixnum = 1 /\ tv_numberp_fixnum = 1 /\ tv_fixnump_fixnum = 1 /\ tv_fixnump_codes = [] /\
  tv_stringp_fixnum = 0 /\ tv_non_null_symbol_p_fixnum = 0``),
 ("header_widetags_source", ``(case header_widetags of [] => 0 | h::_ => h) = src_bignum_widetag /\ (if header_widetags = [] then 0 else LAST header_widetags) = src_unused_array_widetag /\
  src_ratio_widetag = src_bignum_widetag + 4 /\ src_symbol_widetag = 45 /\ src_simple_array_widetag = 129 /\
  src_complex_array_widetag = 249``),
 ("tests_match_sources", ``agrees (\h. h = 17) tv_integerp_codes = T /\
  agrees (\h. h <= 41) tv_numberp_codes = T /\
  agrees (\h. (225 <= h) /\ (h <= 237)) tv_stringp_codes = T /\
  agrees (\h. h = 45) tv_non_null_symbol_p_codes = T /\
  MEM src_single_float_widetag tv_numberp_codes /\ src_single_float_widetag = 25``),
 ("land15", ``!w. 0 <= int_and w 15 /\ int_and w 15 < 16``),
 ("land1", ``!w. 0 <= int_and w 1 /\ int_and w 1 < 2``),
 ("byte_rng", ``!x:int. 0 <= x % 256 /\ x % 256 < 256``),
 ("trunc_land15", ``!w. trunc 64 (int_and w 15) = int_and w 15``),
 ("trunc_land1", ``!w. trunc 64 (int_and w 1) = int_and w 1``),
 ("trunc_byte", ``!x:int. trunc 64 (x % 256) = x % 256``),
 ("nilv_rng", ``0 <= nilv /\ nilv < 2 ** 63``),
 ("land1_testbit", ``!w. (int_and w 1 = 0) = ~(testbit w 0)``),
 ("yields_of", ``!m ws s (b:bool).
  (case run_words (SUC (LENGTH ws)) m ws s of
     SOME s' => s'.regs 10 = (if b then tv else nilv)
   | NONE => F) ==> yields m ws s b``),
 ("ble_41", ``!b:int. (~(~(b = 41) /\ (41 <= b))) = (b <= 41)``),
 ("bls_string", ``!b:int. 0 <= b /\ b < 256 ==>
  (~((12 <= trunc 64 (b - 225)) /\ ~(trunc 64 (b - 225) = 12))) = ((225 <= b) /\ (b <= 237))``),
 ("eq_window", ``!m s x y. regs_ok s ==> s.regs 12 = x ==> s.regs 11 = y ==> s.regs 26 = nilv ==>
  yields m w_eq s (t_eq x y)``),
 ("typep_fixnum_window", ``!m s w. regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
  yields m w_typep_fixnum s (t_fixnump w)``),
 ("integerp_window", ``!m s w. regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
  yields m w_integerp s (t_integerp m w)``),
 ("numberp_window", ``!m s w. regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
  yields m w_numberp s (t_numberp m w)``),
 ("consp_window", ``!m s w. regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
  yields m w_consp s (t_consp w)``),
 ("stringp_window", ``!m s w. regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
  yields m w_stringp s (t_stringp m w)``),
 ("arrayp_window", ``!m s w. regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
  yields m w_arrayp s (t_arrayp m w)``),
 ("symbolp_window", ``!m s w. regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
  yields m w_symbolp s (t_symbolp m w)``),
 ("not_window", ``!m s w. regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
  yields m w_not s (t_null w)``),
 ("null_window", ``!m s w. regs_ok s ==> s.regs 11 = w ==> s.regs 26 = nilv ==>
  yields m w_null s (t_null w)``),
 ("not_null_same_code", ``code_not = code_null``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL SbclTests.SbclTests." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SbclTests.SbclTests." goals;
val _ = export_theory();
