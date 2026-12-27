val _ = (let
  val theories = [
    "buriShen0Core",
    "buriShen0Parse",
    "buriShen0Value",
    "buriA64",
    "buriShen0EncodeArm"
  ]

  val _ = List.app (fn t => load (t ^ "Theory")) theories

  fun checkAxioms () =
    List.app (fn thy =>
      if null (DB.axioms thy) then ()
      else raise Fail ("unexpected axioms in " ^ thy)) theories

  fun checkThm thy name expected =
    let
      val th = DB.fetch thy name
      val ok =
        aconv (concl th) expected
        andalso null (hyp th)
        andalso null (free_vars (concl th))
        andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
        andalso null (DB.axioms thy)
    in
      if ok then print ("PASS " ^ thy ^ "." ^ name ^ "\n")
      else raise Fail ("audit failed for " ^ thy ^ "." ^ name)
    end

  val _ = checkAxioms ()

  val checks = [
    (* --- buriShen0Core (1) --- *)
    ("buriShen0Core", "s0_eval_mono",
      Parse.Term [QUOTE "∀f1 f2 p env e v. s0_eval f1 p env e = SOME v ∧ f1 ≤ f2 ⇒ s0_eval f2 p env e = SOME v"]),

    (* --- buriShen0Parse (8) --- *)
    ("buriShen0Parse", "s0_skip_brace_len",
      Parse.Term [QUOTE "∀depth cs rest. s0_skip_brace depth cs = SOME rest ⇒ LENGTH rest < LENGTH cs"]),
    ("buriShen0Parse", "s0_read_ident_len",
      Parse.Term [QUOTE "∀cs id rest. s0_read_ident cs = (id, rest) ⇒ LENGTH rest ≤ LENGTH cs"]),
    ("buriShen0Parse", "s0_read_digits_len",
      Parse.Term [QUOTE "∀cs ds rest. s0_read_digits cs = (ds, rest) ⇒ LENGTH rest ≤ LENGTH cs"]),
    ("buriShen0Parse", "s0_skip_comment_len",
      Parse.Term [QUOTE "∀cs. LENGTH (s0_skip_comment cs) ≤ LENGTH cs"]),
    ("buriShen0Parse", "s0_parse_prog_empty",
      Parse.Term [QUOTE "∀tbl. s0_parse_prog tbl \"\" = SOME []"]),
    ("buriShen0Parse", "s0_parse_sexps_all_empty",
      Parse.Term [QUOTE "s0_parse_sexps_all [] = SOME []"]),
    ("buriShen0Parse", "s0_tokenize_skip_comment_nl",
      Parse.Term [QUOTE "∀cs. s0_tokenize (\"\\\\\\\\\" ++ cs) = s0_tokenize (s0_skip_comment cs)"]),
    ("buriShen0Parse", "s0_resolve_const_found",
      Parse.Term [QUOTE "∀k v rest. s0_resolve_const ((k, v)::rest) k = SOME v"]),

    (* --- buriShen0Value (37) --- *)
    ("buriShen0Value", "eval_tag",
      Parse.Term [QUOTE "∀x. s0_eval 1 value_prog [] (S0Call \"tag\" [S0LitW x]) = SOME (S0Word (vtag x))"]),
    ("buriShen0Value", "eval_ptr",
      Parse.Term [QUOTE "∀x. s0_eval 1 value_prog [] (S0Call \"ptr\" [S0LitW x]) = SOME (S0Word (vptr x))"]),
    ("buriShen0Value", "eval_pointerp",
      Parse.Term [QUOTE "∀x. s0_eval 2 value_prog [] (S0Call \"pointer?\" [S0LitW x]) = SOME (S0Bool (vis_pointer x))"]),
    ("buriShen0Value", "eval_fixp",
      Parse.Term [QUOTE "∀x. s0_eval 1 value_prog [] (S0Call \"fix?\" [S0LitW x]) = SOME (S0Bool (vis_fix x))"]),
    ("buriShen0Value", "eval_fix",
      Parse.Term [QUOTE "∀n. s0_eval 1 value_prog [] (S0Call \"fix\" [S0LitW n]) = SOME (S0Word (vfix n))"]),
    ("buriShen0Value", "eval_fixval",
      Parse.Term [QUOTE "∀x. s0_eval 1 value_prog [] (S0Call \"fixval\" [S0LitW x]) = SOME (S0Word (vfixval x))"]),
    ("buriShen0Value", "eval_header",
      Parse.Term [QUOTE "∀t n. s0_eval 1 value_prog [] (S0Call \"header\" [S0LitW t; S0LitW n]) = SOME (S0Word (vheader t n))"]),
    ("buriShen0Value", "eval_headerp",
      Parse.Term [QUOTE "∀h. s0_eval 1 value_prog [] (S0Call \"header?\" [S0LitW h]) = SOME (S0Bool (vis_header h))"]),
    ("buriShen0Value", "eval_type",
      Parse.Term [QUOTE "∀h. s0_eval 1 value_prog [] (S0Call \"type\" [S0LitW h]) = SOME (S0Word (vtype h))"]),
    ("buriShen0Value", "eval_size",
      Parse.Term [QUOTE "∀h. s0_eval 1 value_prog [] (S0Call \"size\" [S0LitW h]) = SOME (S0Word (vsize h))"]),
    ("buriShen0Value", "eval_extent",
      Parse.Term [QUOTE "∀t n. s0_eval 1 value_prog [] (S0Call \"extent\" [S0LitW t; S0LitW n]) = SOME (S0Word (vextent t n))"]),
    ("buriShen0Value", "eval_words",
      Parse.Term [QUOTE "∀h. s0_eval 3 value_prog [] (S0Call \"words\" [S0LitW h]) = SOME (S0Word (vwords h))"]),
    ("buriShen0Value", "eval_first",
      Parse.Term [QUOTE "∀h. s0_eval 2 value_prog [] (S0Call \"first\" [S0LitW h]) = SOME (S0Word (vfirst h))"]),
    ("buriShen0Value", "eval_count",
      Parse.Term [QUOTE "∀h. s0_eval 2 value_prog [] (S0Call \"count\" [S0LitW h]) = SOME (S0Word (vcount h))"]),

    ("buriShen0Value", "fix_is_fix",
      Parse.Term [QUOTE "∀n:word64. vis_fix (vfix n)"]),
    ("buriShen0Value", "fix_not_pointer",
      Parse.Term [QUOTE "∀n:word64. ¬vis_pointer (vfix n)"]),
    ("buriShen0Value", "fix_not_header",
      Parse.Term [QUOTE "∀n:word64. ¬vis_header (vfix n)"]),
    ("buriShen0Value", "fixval_fix",
      Parse.Term [QUOTE "∀n:word64. ((63 >< 61) n = (0w:word3) ∨ (63 >< 61) n = (7w:word3)) ⇒ vfixval (vfix n) = n"]),
    ("buriShen0Value", "fix_fits_iff",
      Parse.Term [QUOTE "∀n:word64. ((63 >< 61) n = (0w:word3) ∨ (63 >< 61) n = (7w:word3)) ⇔ -(1w << 61) <= n ∧ n < (1w << 61)"]),
    ("buriShen0Value", "header_is_header",
      Parse.Term [QUOTE "∀t n:word64. vis_header (vheader t n)"]),
    ("buriShen0Value", "header_not_pointer",
      Parse.Term [QUOTE "∀t n:word64. ¬vis_pointer (vheader t n)"]),
    ("buriShen0Value", "header_not_fix",
      Parse.Term [QUOTE "∀t n:word64. ¬vis_fix (vheader t n)"]),
    ("buriShen0Value", "type_header",
      Parse.Term [QUOTE "∀t n:word64. t <+ 16w ⇒ vtype (vheader t n) = t"]),
    ("buriShen0Value", "size_header",
      Parse.Term [QUOTE "∀t n:word64. t <+ 32w ∧ n <+ (1w << 56) ⇒ vsize (vheader t n) = n"]),
    ("buriShen0Value", "ptr_aligned",
      Parse.Term [QUOTE "∀x:word64. (vptr x && 7w) = 0w"]),
    ("buriShen0Value", "ptr_idem",
      Parse.Term [QUOTE "∀x:word64. vptr (vptr x) = vptr x"]),
    ("buriShen0Value", "words_ge_2",
      Parse.Term [QUOTE "∀t n:word64. 1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒ 2w <=+ vwords (vheader t n)"]),
    ("buriShen0Value", "managed_slots_in_bounds",
      Parse.Term [QUOTE "∀t n:word64. 1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒ vfirst (vheader t n) + vcount (vheader t n) <=+ vwords (vheader t n)"]),
    ("buriShen0Value", "pair_slots_in_bounds",
      Parse.Term [QUOTE "∀h:word64. ¬vis_header h ⇒ vwords h = 2w ∧ vfirst h = 0w ∧ vcount h = 2w ∧ vfirst h + vcount h <=+ vwords h"]),

    ("buriShen0Value", "header_shared_is_header",
      Parse.Term [QUOTE "∀t n:word64. vis_header (vheader t n || VM_SHARED)"]),
    ("buriShen0Value", "header_shared_not_pointer",
      Parse.Term [QUOTE "∀t n:word64. ¬vis_pointer (vheader t n || VM_SHARED)"]),
    ("buriShen0Value", "header_shared_not_fix",
      Parse.Term [QUOTE "∀t n:word64. ¬vis_fix (vheader t n || VM_SHARED)"]),
    ("buriShen0Value", "type_header_shared",
      Parse.Term [QUOTE "∀t n:word64. t <+ 16w ⇒ vtype (vheader t n || VM_SHARED) = t"]),
    ("buriShen0Value", "size_header_shared",
      Parse.Term [QUOTE "∀t n:word64. t <+ 32w ∧ n <+ (1w << 56) ⇒ vsize (vheader t n || VM_SHARED) = n"]),
    ("buriShen0Value", "words_ge_2_shared",
      Parse.Term [QUOTE "∀t n:word64. 1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒ 2w <=+ vwords (vheader t n || VM_SHARED)"]),
    ("buriShen0Value", "managed_slots_in_bounds_shared",
      Parse.Term [QUOTE "∀t n:word64. 1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒ vfirst (vheader t n || VM_SHARED) + vcount (vheader t n || VM_SHARED) <=+ vwords (vheader t n || VM_SHARED)"]),
    ("buriShen0Value", "value_src_parses_to_value_prog",
      Parse.Term [QUOTE "s0_parse_prog value_const_table value_src = SOME value_prog"]),

    (* --- buriA64 (2) --- *)
    ("buriA64", "a64_read_xzr",
      Parse.Term [QUOTE "∀s. a64_read_reg s 31w = 0w"]),
    ("buriA64", "a64_write_xzr",
      Parse.Term [QUOTE "∀s v. a64_write_reg s 31w v = s"]),

    (* --- buriShen0EncodeArm (61) --- *)
    ("buriShen0EncodeArm", "a64_decode_movz",
      Parse.Term [QUOTE "∀w:word32. (w && 0x7F800000w) = 0x52800000w ⇒ a64_decode w = SOME (A64Movz (word_bit 31 w) ((4 >< 0) w) ((20 >< 5) w) ((22 >< 21) w))"]),
    ("buriShen0EncodeArm", "a64_decode_movk",
      Parse.Term [QUOTE "∀w:word32. (w && 0x7F800000w) = 0x72800000w ⇒ a64_decode w = SOME (A64Movk (word_bit 31 w) ((4 >< 0) w) ((20 >< 5) w) ((22 >< 21) w))"]),
    ("buriShen0EncodeArm", "a64_decode_csinc",
      Parse.Term [QUOTE "∀w:word32. (w && 0x7FE00C00w) = 0x1A800400w ⇒ a64_decode w = SOME (A64Csinc (word_bit 31 w) ((4 >< 0) w) ((9 >< 5) w) ((20 >< 16) w) ((15 >< 12) w))"]),
    ("buriShen0EncodeArm", "a64_decode_ldr_uoff",
      Parse.Term [QUOTE "∀w:word32. (w && 0xBFC00000w) = 0xB9400000w ⇒ a64_decode w = SOME (A64LdrUoff (word_bit 30 w) ((4 >< 0) w) ((9 >< 5) w) ((21 >< 10) w))"]),
    ("buriShen0EncodeArm", "a64_decode_str_uoff",
      Parse.Term [QUOTE "∀w:word32. (w && 0xBFC00000w) = 0xB9000000w ⇒ a64_decode w = SOME (A64StrUoff (word_bit 30 w) ((4 >< 0) w) ((9 >< 5) w) ((21 >< 10) w))"]),
    ("buriShen0EncodeArm", "a64_decode_adr",
      Parse.Term [QUOTE "∀w:word32. (w && 0x9F000000w) = 0x10000000w ⇒ a64_decode w = SOME (A64Adr ((4 >< 0) w) (((23 >< 5) w : word19) @@ ((30 >< 29) w : word2)))"]),
    ("buriShen0EncodeArm", "a64_decode_cbz",
      Parse.Term [QUOTE "∀w:word32. (w && 0x7F000000w) = 0x34000000w ⇒ a64_decode w = SOME (A64Cbz (word_bit 31 w) ((4 >< 0) w) ((23 >< 5) w))"]),
    ("buriShen0EncodeArm", "a64_decode_cbnz",
      Parse.Term [QUOTE "∀w:word32. (w && 0x7F000000w) = 0x35000000w ⇒ a64_decode w = SOME (A64Cbnz (word_bit 31 w) ((4 >< 0) w) ((23 >< 5) w))"]),
    ("buriShen0EncodeArm", "a64_decode_b",
      Parse.Term [QUOTE "∀w:word32. (w && 0xFC000000w) = 0x14000000w ⇒ a64_decode w = SOME (A64B ((25 >< 0) w))"]),
    ("buriShen0EncodeArm", "a64_decode_bl",
      Parse.Term [QUOTE "∀w:word32. (w && 0xFC000000w) = 0x94000000w ⇒ a64_decode w = SOME (A64Bl ((25 >< 0) w))"]),

    ("buriShen0EncodeArm", "narrow_u5",
      Parse.Term [QUOTE "∀x:word64. x <+ 32w ⇒ x = w2w (w2w x : word5)"]),
    ("buriShen0EncodeArm", "narrow_u16",
      Parse.Term [QUOTE "∀x:word64. x <+ 65536w ⇒ x = w2w (w2w x : word16)"]),
    ("buriShen0EncodeArm", "narrow_u4",
      Parse.Term [QUOTE "∀x:word64. x <+ 16w ⇒ x = w2w (w2w x : word4)"]),
    ("buriShen0EncodeArm", "narrow_u2",
      Parse.Term [QUOTE "∀x:word64. x <+ 4w ⇒ x = w2w (w2w x : word2)"]),
    ("buriShen0EncodeArm", "narrow_slot11",
      Parse.Term [QUOTE "∀slot:word64. 0w <= slot ∧ slot <= 2047w ⇒ slot = w2w (w2w slot : 11 word)"]),

    ("buriShen0EncodeArm", "imm21_offset_exact",
      Parse.Term [QUOTE "∀d:word64. -1048576w <= d ∧ d <= 1048575w ⇒ sw2sw (w2w d : word21) = d"]),
    ("buriShen0EncodeArm", "imm19_offset_exact",
      Parse.Term [QUOTE "∀d:word64. (d && 3w) = 0w ∧ -1048576w <= d ∧ d <= 1048572w ⇒ sw2sw (w2w (d >> 2) : word19) << 2 = d"]),
    ("buriShen0EncodeArm", "imm26_offset_exact",
      Parse.Term [QUOTE "∀d:word64. (d && 3w) = 0w ∧ -134217728w <= d ∧ d <= 134217724w ⇒ sw2sw (w2w (d >> 2) : word26) << 2 = d"]),

    ("buriShen0EncodeArm", "decode_movz_n",
      Parse.Term [QUOTE "∀(r:word5) (n:word16). let w = w2w (enc_movz (w2w r) (w2w n)) : word32 in a64_decode w = SOME (A64Movz F r n 0w)"]),
    ("buriShen0EncodeArm", "decode_movk_n",
      Parse.Term [QUOTE "∀(h:word2) (n:word16). let w = w2w (enc_movk (w2w h) (w2w n)) : word32 in a64_decode w = SOME (A64Movk T 0w n h)"]),
    ("buriShen0EncodeArm", "decode_cset_n",
      Parse.Term [QUOTE "∀(c:word4). let w = w2w (enc_cset (w2w c)) : word32 in a64_decode w = SOME (A64Csinc F 0w 31w 31w c)"]),
    ("buriShen0EncodeArm", "decode_stack_load_n",
      Parse.Term [QUOTE "∀(s:11 word). a64_decode (w2w (enc_stack 4181722080w (w2w s))) = SOME (A64LdrUoff T 0w 31w (w2w s << 1))"]),
    ("buriShen0EncodeArm", "decode_stack_load_second_n",
      Parse.Term [QUOTE "∀(s:11 word). a64_decode (w2w (enc_stack 4181723106w (w2w s))) = SOME (A64LdrUoff T 2w 31w ((w2w s << 1) || 1w))"]),
    ("buriShen0EncodeArm", "decode_stack_load_tag_n",
      Parse.Term [QUOTE "∀(s:11 word). a64_decode (w2w (enc_stack 4181722083w (w2w s))) = SOME (A64LdrUoff T 3w 31w (w2w s << 1))"]),
    ("buriShen0EncodeArm", "decode_stack_replace_n",
      Parse.Term [QUOTE "∀(s:11 word). a64_decode (w2w (enc_stack 4177527776w (w2w s))) = SOME (A64StrUoff T 0w 31w (w2w s << 1))"]),
    ("buriShen0EncodeArm", "decode_stack_replace_second_n",
      Parse.Term [QUOTE "∀(s:11 word). a64_decode (w2w (enc_stack 4177528802w (w2w s))) = SOME (A64StrUoff T 2w 31w ((w2w s << 1) || 1w))"]),
    ("buriShen0EncodeArm", "decode_adr_n",
      Parse.Term [QUOTE "∀(r:word5) (imm:word21). a64_decode (w2w (enc_adr (w2w r) (sw2sw imm))) = SOME (A64Adr r imm)"]),
    ("buriShen0EncodeArm", "decode_test_zero_n",
      Parse.Term [QUOTE "∀zero (imm:word19). a64_decode (w2w (enc_test_zero zero (sw2sw imm << 2))) = SOME (if zero then A64Cbz F 0w imm else A64Cbnz F 0w imm)"]),
    ("buriShen0EncodeArm", "decode_jump_n",
      Parse.Term [QUOTE "∀link (imm:word26). a64_decode (w2w (enc_jump link (sw2sw imm << 2))) = SOME (if link then A64Bl imm else A64B imm)"]),

    ("buriShen0EncodeArm", "decode_enc_movz",
      Parse.Term [QUOTE "∀reg n:word64. reg <+ 32w ∧ n <+ 65536w ⇒ a64_decode (w2w (enc_movz reg n)) = SOME (A64Movz F (w2w reg) (w2w n) 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_movk",
      Parse.Term [QUOTE "∀half n:word64. half <+ 4w ∧ n <+ 65536w ⇒ a64_decode (w2w (enc_movk half n)) = SOME (A64Movk T 0w (w2w n) (w2w half))"]),
    ("buriShen0EncodeArm", "decode_enc_cset",
      Parse.Term [QUOTE "∀iv:word64. iv <+ 16w ⇒ a64_decode (w2w (enc_cset iv)) = SOME (A64Csinc F 0w 31w 31w (w2w iv))"]),
    ("buriShen0EncodeArm", "decode_enc_stack_load",
      Parse.Term [QUOTE "∀slot:word64. 0w <= slot ∧ slot <= 2047w ⇒ a64_decode (w2w (enc_stack 4181722080w slot)) = SOME (A64LdrUoff T 0w 31w (w2w (slot << 1)))"]),
    ("buriShen0EncodeArm", "decode_enc_stack_load_second",
      Parse.Term [QUOTE "∀slot:word64. 0w <= slot ∧ slot <= 2047w ⇒ a64_decode (w2w (enc_stack 4181723106w slot)) = SOME (A64LdrUoff T 2w 31w (w2w ((slot << 1) || 1w)))"]),
    ("buriShen0EncodeArm", "decode_enc_stack_load_tag",
      Parse.Term [QUOTE "∀slot:word64. 0w <= slot ∧ slot <= 2047w ⇒ a64_decode (w2w (enc_stack 4181722083w slot)) = SOME (A64LdrUoff T 3w 31w (w2w (slot << 1)))"]),
    ("buriShen0EncodeArm", "decode_enc_stack_replace",
      Parse.Term [QUOTE "∀slot:word64. 0w <= slot ∧ slot <= 2047w ⇒ a64_decode (w2w (enc_stack 4177527776w slot)) = SOME (A64StrUoff T 0w 31w (w2w (slot << 1)))"]),
    ("buriShen0EncodeArm", "decode_enc_stack_replace_second",
      Parse.Term [QUOTE "∀slot:word64. 0w <= slot ∧ slot <= 2047w ⇒ a64_decode (w2w (enc_stack 4177528802w slot)) = SOME (A64StrUoff T 2w 31w (w2w ((slot << 1) || 1w)))"]),
    ("buriShen0EncodeArm", "decode_enc_adr",
      Parse.Term [QUOTE "∀reg d:word64. reg <+ 32w ∧ -1048576w <= d ∧ d <= 1048575w ⇒ a64_decode (w2w (enc_adr reg d)) = SOME (A64Adr (w2w reg) (w2w d))"]),
    ("buriShen0EncodeArm", "decode_enc_test_zero",
      Parse.Term [QUOTE "∀zero d:word64. (d && 3w) = 0w ∧ -1048576w <= d ∧ d <= 1048572w ⇒ a64_decode (w2w (enc_test_zero zero d)) = SOME (if zero then A64Cbz F 0w (w2w (d >> 2)) else A64Cbnz F 0w (w2w (d >> 2)))"]),
    ("buriShen0EncodeArm", "decode_enc_jump",
      Parse.Term [QUOTE "∀link d:word64. (d && 3w) = 0w ∧ -134217728w <= d ∧ d <= 134217724w ⇒ a64_decode (w2w (enc_jump link d)) = SOME (if link then A64Bl (w2w (d >> 2)) else A64B (w2w (d >> 2)))"]),
    ("buriShen0EncodeArm", "decode_enc_ret",
      Parse.Term [QUOTE "a64_decode (w2w enc_ret) = SOME (A64Ret 30w)"]),

    ("buriShen0EncodeArm", "decode_enc_cmp",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 1795162175w)) = SOME (A64AluReg (w = 1w) A64Cmp 31w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_sdiv_temp",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 448793634w)) = SOME (A64AluReg (w = 1w) A64Sdiv 2w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_udiv_temp",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 448792610w)) = SOME (A64AluReg (w = 1w) A64Udiv 2w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_msub",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 453018688w)) = SOME (A64Msub (w = 1w) 0w 2w 0w 1w)"]),
    ("buriShen0EncodeArm", "decode_enc_add",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 184549408w)) = SOME (A64AluReg (w = 1w) A64Add 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_sub",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 1258291232w)) = SOME (A64AluReg (w = 1w) A64Sub 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_mul",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 453016608w)) = SOME (A64AluReg (w = 1w) A64Mul 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_band",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 167772192w)) = SOME (A64AluReg (w = 1w) A64And 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_bor",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 704643104w)) = SOME (A64AluReg (w = 1w) A64Orr 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_bxor",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 1241514016w)) = SOME (A64AluReg (w = 1w) A64Eor 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_shl",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 448798752w)) = SOME (A64AluReg (w = 1w) A64Lslv 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_sar",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 448800800w)) = SOME (A64AluReg (w = 1w) A64Asrv 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_shr",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 448799776w)) = SOME (A64AluReg (w = 1w) A64Lsrv 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_rotr",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 448801824w)) = SOME (A64AluReg (w = 1w) A64Rorv 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_sdiv",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 448793632w)) = SOME (A64AluReg (w = 1w) A64Sdiv 0w 1w 0w)"]),
    ("buriShen0EncodeArm", "decode_enc_udiv",
      Parse.Term [QUOTE "∀w:word64. (w = 0w ∨ w = 1w) ⇒ a64_decode (w2w (enc_sized w 448792608w)) = SOME (A64AluReg (w = 1w) A64Udiv 0w 1w 0w)"]),

    ("buriShen0EncodeArm", "step_enc_adr",
      Parse.Term [QUOTE "∀s reg d. -1048576w <= d ∧ d <= 1048575w ⇒ a64_step s (A64Adr (w2w reg) (w2w d)) = a64_write_reg s (w2w reg) (s.pc + d) with pc := s.pc + 4w"]),
    ("buriShen0EncodeArm", "step_enc_jump_b",
      Parse.Term [QUOTE "∀s d. (d && 3w) = 0w ∧ -134217728w <= d ∧ d <= 134217724w ⇒ a64_step s (A64B (w2w (d >> 2))) = s with pc := s.pc + d"]),
    ("buriShen0EncodeArm", "step_enc_jump_bl",
      Parse.Term [QUOTE "∀s d. (d && 3w) = 0w ∧ -134217728w <= d ∧ d <= 134217724w ⇒ a64_step s (A64Bl (w2w (d >> 2))) = a64_write_reg s 30w (s.pc + 4w) with pc := s.pc + d"]),
    ("buriShen0EncodeArm", "step_enc_ret",
      Parse.Term [QUOTE "∀s. a64_step s (A64Ret 30w) = s with pc := a64_read_reg s 30w"])
  ]

  val _ = List.app (fn (thy, nm, tm) => checkThm thy nm tm) checks
in
  print ("SHEN0_HOL4_OK " ^ Int.toString (length checks) ^ " audited theorems\n");
  OS.Process.exit OS.Process.success
end)
handle e => (
  print ("SHEN0_HOL4_FAIL " ^ General.exnMessage e ^ "\n");
  OS.Process.exit OS.Process.failure
);
