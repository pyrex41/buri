(* Exact formalization and round-trip decode proofs for shen-jit v0.23's
   tools/shen0/lib/encode-arm.shen0 and branch.shen0 (arm-imm19/arm-imm26).
   Source SHA-256:
     tools/shen0/lib/encode-arm.shen0: 92ba651ca15c96485b1f6d8ffa7f76c0bc8da8a1d7b45e71cc4ce89390468d46
     tools/shen0/lib/branch.shen0:     8669e15d87fe4bc9ec817b86dd668085a847eb0bfe9418af057209a2d1fb582e *)
open HolKernel Parse boolLib bossLib;
open wordsTheory blastLib optionTheory buriA64Theory;

val _ = new_theory "buriShen0EncodeArm";

val _ = Feedback.set_trace "HolSatLib_warn" 0;

(* --- Exact word64 encoding formulas from encode-arm.shen0 & branch.shen0 --- *)

Definition enc_imm19_def:
  enc_imm19 (d:word64) : word64 = ((d >> 2) && 524287w) << 5
End

Definition enc_imm26_def:
  enc_imm26 (d:word64) : word64 = (d >> 2) && 67108863w
End

Definition enc_sized_def:
  enc_sized (w:word64) (op:word64) : word64 = op || (w << 31)
End

Definition enc_movz_def:
  enc_movz (reg:word64) (n:word64) : word64 =
    0x52800000w || (reg || (n << 5))
End

Definition enc_movk_def:
  enc_movk (half:word64) (n:word64) : word64 =
    0xF2800000w || ((half << 21) || (n << 5))
End

Definition enc_cset_def:
  enc_cset (inv:word64) : word64 = 446629856w || (inv << 12)
End

Definition enc_stack_def:
  enc_stack (op:word64) (slot:word64) : word64 = op || (slot << 11)
End

Definition enc_adr_def:
  enc_adr (reg:word64) (d:word64) : word64 =
    (268435456w || reg) || (((d && 3w) << 29) || enc_imm19 d)
End

Definition enc_test_zero_def:
  enc_test_zero (zero:bool) (d:word64) : word64 =
    (if zero then 872415232w else 889192448w) || enc_imm19 d
End

Definition enc_jump_def:
  enc_jump (link:bool) (d:word64) : word64 =
    (if link then 0x94000000w else 0x14000000w) || enc_imm26 d
End

Definition enc_ret_def:
  enc_ret : word64 = 3596551104w
End

(* --- Reusable 32-bit decode inversion lemmas --- *)

Theorem a64_decode_movz:
  ∀w:word32. (w && 0x7F800000w) = 0x52800000w ⇒
    a64_decode w = SOME (A64Movz (word_bit 31 w) ((4 >< 0) w) ((20 >< 5) w) ((22 >< 21) w))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x14000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x94000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x9F000000w) ≠ 0x10000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x34000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x35000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

Theorem a64_decode_movk:
  ∀w:word32. (w && 0x7F800000w) = 0x72800000w ⇒
    a64_decode w = SOME (A64Movk (word_bit 31 w) ((4 >< 0) w) ((20 >< 5) w) ((22 >< 21) w))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x14000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x94000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x9F000000w) ≠ 0x10000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x34000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x35000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F800000w) ≠ 0x52800000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

Theorem a64_decode_csinc:
  ∀w:word32. (w && 0x7FE00C00w) = 0x1A800400w ⇒
    a64_decode w = SOME (A64Csinc (word_bit 31 w) ((4 >< 0) w) ((9 >< 5) w) ((20 >< 16) w) ((15 >< 12) w))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x14000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x94000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x9F000000w) ≠ 0x10000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x34000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x35000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F800000w) ≠ 0x52800000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F800000w) ≠ 0x72800000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

Theorem a64_decode_ldr_uoff:
  ∀w:word32. (w && 0xBFC00000w) = 0xB9400000w ⇒
    a64_decode w = SOME (A64LdrUoff (word_bit 30 w) ((4 >< 0) w) ((9 >< 5) w) ((21 >< 10) w))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x14000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x94000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x9F000000w) ≠ 0x10000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x34000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x35000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F800000w) ≠ 0x52800000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F800000w) ≠ 0x72800000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7FE00C00w) ≠ 0x1A800400w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

Theorem a64_decode_str_uoff:
  ∀w:word32. (w && 0xBFC00000w) = 0xB9000000w ⇒
    a64_decode w = SOME (A64StrUoff (word_bit 30 w) ((4 >< 0) w) ((9 >< 5) w) ((21 >< 10) w))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x14000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x94000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x9F000000w) ≠ 0x10000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x34000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x35000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F800000w) ≠ 0x52800000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F800000w) ≠ 0x72800000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7FE00C00w) ≠ 0x1A800400w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xBFC00000w) ≠ 0xB9400000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

Theorem a64_decode_adr:
  ∀w:word32. (w && 0x9F000000w) = 0x10000000w ⇒
    a64_decode w = SOME (A64Adr ((4 >< 0) w) (((23 >< 5) w : word19) @@ ((30 >< 29) w : word2)))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x14000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x94000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

Theorem a64_decode_cbz:
  ∀w:word32. (w && 0x7F000000w) = 0x34000000w ⇒
    a64_decode w = SOME (A64Cbz (word_bit 31 w) ((4 >< 0) w) ((23 >< 5) w))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x14000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x94000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x9F000000w) ≠ 0x10000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

Theorem a64_decode_cbnz:
  ∀w:word32. (w && 0x7F000000w) = 0x35000000w ⇒
    a64_decode w = SOME (A64Cbnz (word_bit 31 w) ((4 >< 0) w) ((23 >< 5) w))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x14000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x94000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x9F000000w) ≠ 0x10000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0x7F000000w) ≠ 0x34000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

Theorem a64_decode_b:
  ∀w:word32. (w && 0xFC000000w) = 0x14000000w ⇒
    a64_decode w = SOME (A64B ((25 >< 0) w))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

Theorem a64_decode_bl:
  ∀w:word32. (w && 0xFC000000w) = 0x94000000w ⇒
    a64_decode w = SOME (A64Bl ((25 >< 0) w))
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(w && 0xFFFFFC1Fw) ≠ 0xD65F0000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  ‘(w && 0xFC000000w) ≠ 0x14000000w’ by (qpat_x_assum ‘(w && _) = _’ mp_tac >> BBLAST_TAC) >>
  gs[]
QED

(* --- Single-variable range narrowing lemmas (instant) --- *)

Theorem narrow_u5:
  ∀x:word64. x <+ 32w ⇒ x = w2w (w2w x : word5)
Proof
  BBLAST_TAC
QED

Theorem narrow_u16:
  ∀x:word64. x <+ 65536w ⇒ x = w2w (w2w x : word16)
Proof
  BBLAST_TAC
QED

Theorem narrow_u4:
  ∀x:word64. x <+ 16w ⇒ x = w2w (w2w x : word4)
Proof
  BBLAST_TAC
QED

Theorem narrow_u2:
  ∀x:word64. x <+ 4w ⇒ x = w2w (w2w x : word2)
Proof
  BBLAST_TAC
QED

Theorem narrow_slot11:
  ∀slot:word64. 0w <= slot ∧ slot <= 2047w ⇒ slot = w2w (w2w slot : 11 word)
Proof
  BBLAST_TAC
QED

(* --- Exact sign-extended displacement recovery lemmas --- *)

Theorem imm21_offset_exact:
  ∀d:word64. -1048576w <= d ∧ d <= 1048575w ⇒ sw2sw (w2w d : word21) = d
Proof
  BBLAST_TAC
QED

Theorem imm19_offset_exact:
  ∀d:word64. (d && 3w) = 0w ∧ -1048576w <= d ∧ d <= 1048572w ⇒
    sw2sw (w2w (d >> 2) : word19) << 2 = d
Proof
  BBLAST_TAC
QED

Theorem imm26_offset_exact:
  ∀d:word64. (d && 3w) = 0w ∧ -134217728w <= d ∧ d <= 134217724w ⇒
    sw2sw (w2w (d >> 2) : word26) << 2 = d
Proof
  BBLAST_TAC
QED

(* --- Unconstrained narrow-word round-trip lemmas (instant BBLAST!) --- *)

Theorem decode_movz_n:
  ∀(r:word5) (n:word16).
    let w = w2w (enc_movz (w2w r) (w2w n)) : word32 in
      a64_decode w = SOME (A64Movz F r n 0w)
Proof
  rpt strip_tac >> simp[LET_THM] >>
  ‘(w2w (enc_movz (w2w r) (w2w n)) : word32) && 0x7F800000w = 0x52800000w’ by
    (simp[enc_movz_def] >> BBLAST_TAC) >>
  drule a64_decode_movz >> disch_then (fn th => simp[th]) >>
  simp[enc_movz_def] >> BBLAST_TAC
QED

Theorem decode_movk_n:
  ∀(h:word2) (n:word16).
    let w = w2w (enc_movk (w2w h) (w2w n)) : word32 in
      a64_decode w = SOME (A64Movk T 0w n h)
Proof
  rpt strip_tac >> simp[LET_THM] >>
  ‘(w2w (enc_movk (w2w h) (w2w n)) : word32) && 0x7F800000w = 0x72800000w’ by
    (simp[enc_movk_def] >> BBLAST_TAC) >>
  drule a64_decode_movk >> disch_then (fn th => simp[th]) >>
  simp[enc_movk_def] >> BBLAST_TAC
QED

Theorem decode_cset_n:
  ∀(c:word4).
    let w = w2w (enc_cset (w2w c)) : word32 in
      a64_decode w = SOME (A64Csinc F 0w 31w 31w c)
Proof
  rpt strip_tac >> simp[LET_THM] >>
  ‘(w2w (enc_cset (w2w c)) : word32) && 0x7FE00C00w = 0x1A800400w’ by
    (simp[enc_cset_def] >> BBLAST_TAC) >>
  drule a64_decode_csinc >> disch_then (fn th => simp[th]) >>
  simp[enc_cset_def] >> BBLAST_TAC
QED

Theorem decode_stack_load_n:
  ∀(s:11 word).
    a64_decode (w2w (enc_stack 4181722080w (w2w s))) =
      SOME (A64LdrUoff T 0w 31w (w2w s << 1))
Proof
  rpt strip_tac >>
  ‘(w2w (enc_stack 4181722080w (w2w s)) : word32) && 0xBFC00000w = 0xB9400000w’ by
    (simp[enc_stack_def] >> BBLAST_TAC) >>
  drule a64_decode_ldr_uoff >> disch_then (fn th => simp[th]) >>
  simp[enc_stack_def] >> BBLAST_TAC
QED

Theorem decode_stack_load_second_n:
  ∀(s:11 word).
    a64_decode (w2w (enc_stack 4181723106w (w2w s))) =
      SOME (A64LdrUoff T 2w 31w ((w2w s << 1) || 1w))
Proof
  rpt strip_tac >>
  ‘(w2w (enc_stack 4181723106w (w2w s)) : word32) && 0xBFC00000w = 0xB9400000w’ by
    (simp[enc_stack_def] >> BBLAST_TAC) >>
  drule a64_decode_ldr_uoff >> disch_then (fn th => simp[th]) >>
  simp[enc_stack_def] >> BBLAST_TAC
QED

Theorem decode_stack_load_tag_n:
  ∀(s:11 word).
    a64_decode (w2w (enc_stack 4181722083w (w2w s))) =
      SOME (A64LdrUoff T 3w 31w (w2w s << 1))
Proof
  rpt strip_tac >>
  ‘(w2w (enc_stack 4181722083w (w2w s)) : word32) && 0xBFC00000w = 0xB9400000w’ by
    (simp[enc_stack_def] >> BBLAST_TAC) >>
  drule a64_decode_ldr_uoff >> disch_then (fn th => simp[th]) >>
  simp[enc_stack_def] >> BBLAST_TAC
QED

Theorem decode_stack_replace_n:
  ∀(s:11 word).
    a64_decode (w2w (enc_stack 4177527776w (w2w s))) =
      SOME (A64StrUoff T 0w 31w (w2w s << 1))
Proof
  rpt strip_tac >>
  ‘(w2w (enc_stack 4177527776w (w2w s)) : word32) && 0xBFC00000w = 0xB9000000w’ by
    (simp[enc_stack_def] >> BBLAST_TAC) >>
  drule a64_decode_str_uoff >> disch_then (fn th => simp[th]) >>
  simp[enc_stack_def] >> BBLAST_TAC
QED

Theorem decode_stack_replace_second_n:
  ∀(s:11 word).
    a64_decode (w2w (enc_stack 4177528802w (w2w s))) =
      SOME (A64StrUoff T 2w 31w ((w2w s << 1) || 1w))
Proof
  rpt strip_tac >>
  ‘(w2w (enc_stack 4177528802w (w2w s)) : word32) && 0xBFC00000w = 0xB9000000w’ by
    (simp[enc_stack_def] >> BBLAST_TAC) >>
  drule a64_decode_str_uoff >> disch_then (fn th => simp[th]) >>
  simp[enc_stack_def] >> BBLAST_TAC
QED

Theorem decode_adr_n:
  ∀(r:word5) (imm:word21).
    a64_decode (w2w (enc_adr (w2w r) (sw2sw imm))) = SOME (A64Adr r imm)
Proof
  rpt strip_tac >>
  ‘(w2w (enc_adr (w2w r) (sw2sw imm)) : word32) && 0x9F000000w = 0x10000000w’ by
    (simp[enc_adr_def, enc_imm19_def] >> BBLAST_TAC) >>
  drule a64_decode_adr >> disch_then (fn th => simp[th]) >>
  simp[enc_adr_def, enc_imm19_def] >> BBLAST_TAC
QED

Theorem decode_test_zero_n:
  ∀zero (imm:word19).
    a64_decode (w2w (enc_test_zero zero (sw2sw imm << 2))) =
      SOME (if zero then A64Cbz F 0w imm else A64Cbnz F 0w imm)
Proof
  Cases >> rpt strip_tac
  >- (‘(w2w (enc_test_zero T (sw2sw imm << 2)) : word32) && 0x7F000000w = 0x34000000w’ by
        (simp[enc_test_zero_def, enc_imm19_def] >> BBLAST_TAC) >>
      drule a64_decode_cbz >> disch_then (fn th => simp[th]) >>
      simp[enc_test_zero_def, enc_imm19_def] >> BBLAST_TAC)
  >- (‘(w2w (enc_test_zero F (sw2sw imm << 2)) : word32) && 0x7F000000w = 0x35000000w’ by
        (simp[enc_test_zero_def, enc_imm19_def] >> BBLAST_TAC) >>
      drule a64_decode_cbnz >> disch_then (fn th => simp[th]) >>
      simp[enc_test_zero_def, enc_imm19_def] >> BBLAST_TAC)
QED

Theorem decode_jump_n:
  ∀link (imm:word26).
    a64_decode (w2w (enc_jump link (sw2sw imm << 2))) =
      SOME (if link then A64Bl imm else A64B imm)
Proof
  Cases >> rpt strip_tac
  >- (‘(w2w (enc_jump T (sw2sw imm << 2)) : word32) && 0xFC000000w = 0x94000000w’ by
        (simp[enc_jump_def, enc_imm26_def] >> BBLAST_TAC) >>
      drule a64_decode_bl >> disch_then (fn th => simp[th]) >>
      simp[enc_jump_def, enc_imm26_def] >> BBLAST_TAC)
  >- (‘(w2w (enc_jump F (sw2sw imm << 2)) : word32) && 0xFC000000w = 0x14000000w’ by
        (simp[enc_jump_def, enc_imm26_def] >> BBLAST_TAC) >>
      drule a64_decode_b >> disch_then (fn th => simp[th]) >>
      simp[enc_jump_def, enc_imm26_def] >> BBLAST_TAC)
QED

(* --- Exact decode round-trip theorems (zero cheat, zero axioms) --- *)

Theorem decode_enc_movz:
  ∀reg n:word64.
    reg <+ 32w ∧ n <+ 65536w ⇒
    a64_decode (w2w (enc_movz reg n)) = SOME (A64Movz F (w2w reg) (w2w n) 0w)
Proof
  rpt strip_tac >>
  qspecl_then [‘w2w reg : word5’, ‘w2w n : word16’] mp_tac decode_movz_n >>
  simp[LET_THM, GSYM narrow_u5, GSYM narrow_u16]
QED

Theorem decode_enc_movk:
  ∀half n:word64.
    half <+ 4w ∧ n <+ 65536w ⇒
    a64_decode (w2w (enc_movk half n)) = SOME (A64Movk T 0w (w2w n) (w2w half))
Proof
  rpt strip_tac >>
  qspecl_then [‘w2w half : word2’, ‘w2w n : word16’] mp_tac decode_movk_n >>
  simp[LET_THM, GSYM narrow_u2, GSYM narrow_u16]
QED

Theorem decode_enc_cset:
  ∀iv:word64.
    iv <+ 16w ⇒
    a64_decode (w2w (enc_cset iv)) = SOME (A64Csinc F 0w 31w 31w (w2w iv))
Proof
  rpt strip_tac >>
  qspec_then ‘w2w iv : word4’ mp_tac decode_cset_n >>
  simp[LET_THM, GSYM narrow_u4]
QED

Theorem decode_enc_stack_load:
  ∀slot:word64.
    0w <= slot ∧ slot <= 2047w ⇒
    a64_decode (w2w (enc_stack 4181722080w slot)) =
      SOME (A64LdrUoff T 0w 31w (w2w (slot << 1)))
Proof
  rpt strip_tac >>
  qspec_then ‘w2w slot : 11 word’ mp_tac decode_stack_load_n >>
  ‘(w2w (w2w slot : 11 word) : word12) << 1 = w2w (slot << 1)’ by
    (rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  simp[GSYM narrow_slot11]
QED

Theorem decode_enc_stack_load_second:
  ∀slot:word64.
    0w <= slot ∧ slot <= 2047w ⇒
    a64_decode (w2w (enc_stack 4181723106w slot)) =
      SOME (A64LdrUoff T 2w 31w (w2w ((slot << 1) || 1w)))
Proof
  rpt strip_tac >>
  qspec_then ‘w2w slot : 11 word’ mp_tac decode_stack_load_second_n >>
  ‘((w2w (w2w slot : 11 word) : word12) << 1) || 1w = w2w ((slot << 1) || 1w)’ by
    (rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  simp[GSYM narrow_slot11]
QED

Theorem decode_enc_stack_load_tag:
  ∀slot:word64.
    0w <= slot ∧ slot <= 2047w ⇒
    a64_decode (w2w (enc_stack 4181722083w slot)) =
      SOME (A64LdrUoff T 3w 31w (w2w (slot << 1)))
Proof
  rpt strip_tac >>
  qspec_then ‘w2w slot : 11 word’ mp_tac decode_stack_load_tag_n >>
  ‘(w2w (w2w slot : 11 word) : word12) << 1 = w2w (slot << 1)’ by
    (rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  simp[GSYM narrow_slot11]
QED

Theorem decode_enc_stack_replace:
  ∀slot:word64.
    0w <= slot ∧ slot <= 2047w ⇒
    a64_decode (w2w (enc_stack 4177527776w slot)) =
      SOME (A64StrUoff T 0w 31w (w2w (slot << 1)))
Proof
  rpt strip_tac >>
  qspec_then ‘w2w slot : 11 word’ mp_tac decode_stack_replace_n >>
  ‘(w2w (w2w slot : 11 word) : word12) << 1 = w2w (slot << 1)’ by
    (rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  simp[GSYM narrow_slot11]
QED

Theorem decode_enc_stack_replace_second:
  ∀slot:word64.
    0w <= slot ∧ slot <= 2047w ⇒
    a64_decode (w2w (enc_stack 4177528802w slot)) =
      SOME (A64StrUoff T 2w 31w (w2w ((slot << 1) || 1w)))
Proof
  rpt strip_tac >>
  qspec_then ‘w2w slot : 11 word’ mp_tac decode_stack_replace_second_n >>
  ‘((w2w (w2w slot : 11 word) : word12) << 1) || 1w = w2w ((slot << 1) || 1w)’ by
    (rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  simp[GSYM narrow_slot11]
QED

Theorem decode_enc_adr:
  ∀reg d:word64.
    reg <+ 32w ∧ -1048576w <= d ∧ d <= 1048575w ⇒
    a64_decode (w2w (enc_adr reg d)) = SOME (A64Adr (w2w reg) (w2w d))
Proof
  rpt strip_tac >>
  qspecl_then [‘w2w reg : word5’, ‘w2w d : word21’] mp_tac decode_adr_n >>
  simp[GSYM narrow_u5, imm21_offset_exact]
QED

Theorem decode_enc_test_zero:
  ∀zero d:word64.
    (d && 3w) = 0w ∧ -1048576w <= d ∧ d <= 1048572w ⇒
    a64_decode (w2w (enc_test_zero zero d)) =
      SOME (if zero then A64Cbz F 0w (w2w (d >> 2))
            else A64Cbnz F 0w (w2w (d >> 2)))
Proof
  rpt strip_tac >>
  qspecl_then [‘zero’, ‘w2w (d >> 2) : word19’] mp_tac decode_test_zero_n >>
  simp[imm19_offset_exact]
QED

Theorem decode_enc_jump:
  ∀link d:word64.
    (d && 3w) = 0w ∧ -134217728w <= d ∧ d <= 134217724w ⇒
    a64_decode (w2w (enc_jump link d)) =
      SOME (if link then A64Bl (w2w (d >> 2))
            else A64B (w2w (d >> 2)))
Proof
  rpt strip_tac >>
  qspecl_then [‘link’, ‘w2w (d >> 2) : word26’] mp_tac decode_jump_n >>
  simp[imm26_offset_exact]
QED

Theorem decode_enc_ret:
  a64_decode (w2w enc_ret) = SOME (A64Ret 30w)
Proof
  simp[enc_ret_def] >> EVAL_TAC
QED

(* --- All 16 arm-sized ALU instruction round-trip decode theorems --- *)

val dec_rw = [a64_decode_def, a64_decode_dp2_op_def];

Theorem decode_enc_cmp:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 1795162175w)) =
      SOME (A64AluReg (w = 1w) A64Cmp 31w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_sdiv_temp:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 448793634w)) =
      SOME (A64AluReg (w = 1w) A64Sdiv 2w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_udiv_temp:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 448792610w)) =
      SOME (A64AluReg (w = 1w) A64Udiv 2w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_msub:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 453018688w)) =
      SOME (A64Msub (w = 1w) 0w 2w 0w 1w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_add:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 184549408w)) =
      SOME (A64AluReg (w = 1w) A64Add 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_sub:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 1258291232w)) =
      SOME (A64AluReg (w = 1w) A64Sub 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_mul:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 453016608w)) =
      SOME (A64AluReg (w = 1w) A64Mul 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_band:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 167772192w)) =
      SOME (A64AluReg (w = 1w) A64And 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_bor:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 704643104w)) =
      SOME (A64AluReg (w = 1w) A64Orr 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_bxor:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 1241514016w)) =
      SOME (A64AluReg (w = 1w) A64Eor 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_shl:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 448798752w)) =
      SOME (A64AluReg (w = 1w) A64Lslv 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_sar:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 448800800w)) =
      SOME (A64AluReg (w = 1w) A64Asrv 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_shr:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 448799776w)) =
      SOME (A64AluReg (w = 1w) A64Lsrv 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_rotr:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 448801824w)) =
      SOME (A64AluReg (w = 1w) A64Rorv 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_sdiv:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 448793632w)) =
      SOME (A64AluReg (w = 1w) A64Sdiv 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

Theorem decode_enc_udiv:
  ∀w:word64. (w = 0w ∨ w = 1w) ⇒
    a64_decode (w2w (enc_sized w 448792608w)) =
      SOME (A64AluReg (w = 1w) A64Udiv 0w 1w 0w)
Proof
  rpt strip_tac >> gvs (enc_sized_def :: dec_rw) >> EVAL_TAC
QED

(* --- Semantic execution theorems for encoded PC-relative/control ops --- *)

Theorem step_enc_adr:
  ∀s reg d.
    -1048576w <= d ∧ d <= 1048575w ⇒
    a64_step s (A64Adr (w2w reg) (w2w d)) =
      a64_write_reg s (w2w reg) (s.pc + d) with pc := s.pc + 4w
Proof
  simp[a64_step_def, imm21_offset_exact]
QED

Theorem step_enc_jump_b:
  ∀s d.
    (d && 3w) = 0w ∧ -134217728w <= d ∧ d <= 134217724w ⇒
    a64_step s (A64B (w2w (d >> 2))) = s with pc := s.pc + d
Proof
  simp[a64_step_def, imm26_offset_exact]
QED

Theorem step_enc_jump_bl:
  ∀s d.
    (d && 3w) = 0w ∧ -134217728w <= d ∧ d <= 134217724w ⇒
    a64_step s (A64Bl (w2w (d >> 2))) =
      a64_write_reg s 30w (s.pc + 4w) with pc := s.pc + d
Proof
  simp[a64_step_def, imm26_offset_exact]
QED

Theorem step_enc_ret:
  ∀s. a64_step s (A64Ret 30w) = s with pc := a64_read_reg s 30w
Proof
  simp[a64_step_def]
QED

val _ = export_theory ();
