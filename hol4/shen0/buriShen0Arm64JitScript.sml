(* ARM64 JIT block semantics and per-instruction translation validation
   refining buriShen0Bytecode.bc_step over exact word32 AArch64 encodings
   via buriA64.a64_decode and buriA64.a64_step. *)
open HolKernel Parse boolLib bossLib;
open wordsTheory integerTheory integer_wordTheory blastLib optionTheory listTheory
     arithmeticTheory combinTheory
     buriA64Theory buriShen0EncodeArmTheory buriShen0BytecodeTheory
     buriShen0HeapTheory buriShen0MemTheory buriShen0ValueTheory;

val _ = new_theory "buriShen0Arm64Jit";

val _ = Feedback.set_trace "HolSatLib_warn" 0;

(* --- Little-endian 64-bit memory accessors over buriA64 byte memory --- *)

Definition read_u64_def:
  read_u64 (mem:word64 -> word8) (addr:word64) : word64 =
    a64_load_le mem addr 8
End

Definition write_u64_def:
  write_u64 (mem:word64 -> word8) (addr:word64) (v:word64) : word64 -> word8 =
    a64_store_le mem addr v 8
End

(* --- Bytecode-to-ARM64 register/memory state relation --- *)

(* Bytecode registers 0..15 map directly to ARM64 GPRs x0..x15 (x0 = arg0 / return,
   x1 = arg1, x2 = arg2, ...). Scratch registers x16..x18 and link register x30
   are unconstrained by arm64_state_rel. *)
Definition arm64_state_rel_def:
  arm64_state_rel (bc:bc_state) (a64:a64_state) ⇔
    (∀r. r < 16 ⇒ a64.regs (n2w r) = bc.regs r) ∧
    (∀addr. aligned8 addr ⇒ read_u64 a64.mem addr = bc.heap.mem addr)
End

(* --- Word32 instruction-buffer execution semantics --- *)

(* Fetch EL (w2n ((st.pc - base) >>> 2)) code, decode via a64_decode, step via
   a64_step, and stop cleanly on A64Ret returning SOME st'. *)
Definition a64_run_words_from_def:
  a64_run_words_from 0 (base:word64) (code:word32 list) (st:a64_state) = NONE ∧
  a64_run_words_from (SUC fuel) base code st =
    let off = st.pc - base in
    if (off && 3w) ≠ 0w then NONE
    else
      let idx = w2n (off >>> 2) in
      if idx ≥ LENGTH code then NONE
      else
        case a64_decode (EL idx code) of
          NONE => NONE
        | SOME (A64Ret rn) => SOME (a64_step st (A64Ret rn))
        | SOME ins => a64_run_words_from fuel base code (a64_step st ins)
End

Definition a64_run_words_def:
  a64_run_words (fuel:num) (code:word32 list) (st:a64_state) : a64_state option =
    a64_run_words_from fuel st.pc code st
End

(* --- Exact 64-bit AArch64 word32 instruction encoders --- *)

Definition a64_enc_movz64_def:
  a64_enc_movz64 (rd:word5) (imm16:word16) : word32 =
    w2w (enc_sized 1w (enc_movz (w2w rd) (w2w imm16)))
End

Definition a64_enc_movk64_def:
  a64_enc_movk64 (rd:word5) (imm16:word16) (hw:word2) : word32 =
    0xF2800000w || (w2w hw << 21) || (w2w imm16 << 5) || w2w rd
End

Definition a64_enc_add64_def:
  a64_enc_add64 (rd:word5) (rn:word5) (rm:word5) : word32 =
    0x8B000000w || (w2w rm << 16) || (w2w rn << 5) || w2w rd
End

Definition a64_enc_sub64_def:
  a64_enc_sub64 (rd:word5) (rn:word5) (rm:word5) : word32 =
    0xCB000000w || (w2w rm << 16) || (w2w rn << 5) || w2w rd
End

Definition a64_enc_mul64_def:
  a64_enc_mul64 (rd:word5) (rn:word5) (rm:word5) : word32 =
    0x9B007C00w || (w2w rm << 16) || (w2w rn << 5) || w2w rd
End

Definition a64_enc_orr64_def:
  a64_enc_orr64 (rd:word5) (rn:word5) (rm:word5) : word32 =
    0xAA000000w || (w2w rm << 16) || (w2w rn << 5) || w2w rd
End

Definition a64_enc_mov64_def:
  a64_enc_mov64 (rd:word5) (rm:word5) : word32 =
    a64_enc_orr64 rd 31w rm
End

Definition a64_enc_lslv64_def:
  a64_enc_lslv64 (rd:word5) (rn:word5) (rm:word5) : word32 =
    0x9AC02000w || (w2w rm << 16) || (w2w rn << 5) || w2w rd
End

Definition a64_enc_lsrv64_def:
  a64_enc_lsrv64 (rd:word5) (rn:word5) (rm:word5) : word32 =
    0x9AC02400w || (w2w rm << 16) || (w2w rn << 5) || w2w rd
End

Definition a64_enc_asrv64_def:
  a64_enc_asrv64 (rd:word5) (rn:word5) (rm:word5) : word32 =
    0x9AC02800w || (w2w rm << 16) || (w2w rn << 5) || w2w rd
End

Definition a64_enc_ldr64_def:
  a64_enc_ldr64 (rt:word5) (rn:word5) (imm12:word12) : word32 =
    0xF9400000w || (w2w imm12 << 10) || (w2w rn << 5) || w2w rt
End

Definition a64_enc_ret30_def:
  a64_enc_ret30 : word32 = w2w enc_ret
End

(* --- Compiled ARM64 machine-code block emitters per bytecode op --- *)

Definition a64_emit_mov_def:
  a64_emit_mov (rd:num) (rs:num) : word32 list =
    [a64_enc_mov64 (n2w rd) (n2w rs)]
End

Definition a64_emit_lit64_def:
  a64_emit_lit64 (rd:num) (w:word64) : word32 list =
    [a64_enc_movz64 (n2w rd) ((15 >< 0) w);
     a64_enc_movk64 (n2w rd) ((31 >< 16) w) 1w;
     a64_enc_movk64 (n2w rd) ((47 >< 32) w) 2w;
     a64_enc_movk64 (n2w rd) ((63 >< 48) w) 3w]
End

Definition a64_emit_lit_fix_def:
  a64_emit_lit_fix (rd:num) (n:word64) : word32 list =
    a64_emit_lit64 rd (vfix n)
End

Definition a64_emit_lit_fix_u16_def:
  a64_emit_lit_fix_u16 (rd:num) (n:word64) : word32 list =
    [a64_enc_movz64 (n2w rd) (w2w (vfix n))]
End

Definition a64_emit_add_fix_def:
  a64_emit_add_fix (rd:num) (r1:num) (r2:num) : word32 list =
    [a64_enc_add64 (n2w rd) (n2w r1) (n2w r2)]
End

Definition a64_emit_sub_fix_def:
  a64_emit_sub_fix (rd:num) (r1:num) (r2:num) : word32 list =
    [a64_enc_sub64 (n2w rd) (n2w r1) (n2w r2)]
End

(* Tagged fixnum multiply: untag both operands via ASRV #2 (vfixval),
   MUL, and re-tag via LSLV #2 (vfix), using scratch x16..x18. *)
Definition a64_emit_mul_fix_def:
  a64_emit_mul_fix (rd:num) (r1:num) (r2:num) : word32 list =
    [a64_enc_movz64 16w 2w;
     a64_enc_asrv64 17w (n2w r1) 16w;
     a64_enc_asrv64 18w (n2w r2) 16w;
     a64_enc_mul64 (n2w rd) 17w 18w;
     a64_enc_lslv64 (n2w rd) (n2w rd) 16w]
End

(* Tagged pair car load: untag TAG_PAIR via LSRV #3; LSLV #3 (= vptr)
   and LDR 64-bit word from little-endian ARM64 memory, using scratch x16..x17. *)
Definition a64_emit_hd_def:
  a64_emit_hd (rd:num) (rs:num) : word32 list =
    [a64_enc_movz64 16w 3w;
     a64_enc_lsrv64 17w (n2w rs) 16w;
     a64_enc_lslv64 17w 17w 16w;
     a64_enc_ldr64 (n2w rd) 17w 0w]
End

(* Return bytecode register rs in AAPCS return register x0 and RET x30. *)
Definition a64_emit_ret_def:
  a64_emit_ret (rs:num) : word32 list =
    [a64_enc_mov64 0w (n2w rs); a64_enc_ret30]
End

(* --- Exact decode round-trip theorems for all block encoders --- *)

Theorem decode_a64_enc_movz64:
  ∀rd imm16. a64_decode (a64_enc_movz64 rd imm16) = SOME (A64Movz T rd imm16 0w)
Proof
  rpt strip_tac >>
  ‘a64_enc_movz64 rd imm16 && 0x7F800000w = 0x52800000w’ by
    (simp[a64_enc_movz64_def, enc_sized_def, enc_movz_def] >> BBLAST_TAC) >>
  drule a64_decode_movz >> disch_then (fn th => simp[th]) >>
  simp[a64_enc_movz64_def, enc_sized_def, enc_movz_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_movk64:
  ∀rd imm16 hw. a64_decode (a64_enc_movk64 rd imm16 hw) = SOME (A64Movk T rd imm16 hw)
Proof
  rpt strip_tac >>
  ‘a64_enc_movk64 rd imm16 hw && 0x7F800000w = 0x72800000w’ by
    (simp[a64_enc_movk64_def] >> BBLAST_TAC) >>
  drule a64_decode_movk >> disch_then (fn th => simp[th]) >>
  simp[a64_enc_movk64_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_ldr64:
  ∀rt rn imm12. a64_decode (a64_enc_ldr64 rt rn imm12) = SOME (A64LdrUoff T rt rn imm12)
Proof
  rpt strip_tac >>
  ‘a64_enc_ldr64 rt rn imm12 && 0xBFC00000w = 0xB9400000w’ by
    (simp[a64_enc_ldr64_def] >> BBLAST_TAC) >>
  drule a64_decode_ldr_uoff >> disch_then (fn th => simp[th]) >>
  simp[a64_enc_ldr64_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_add64:
  ∀rd rn rm. a64_decode (a64_enc_add64 rd rn rm) = SOME (A64AluReg T A64Add rd rn rm)
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(a64_enc_add64 rd rn rm && 0xFFFFFC1Fw) ≠ 0xD65F0000w ∧
   (a64_enc_add64 rd rn rm && 0xFC000000w) ≠ 0x14000000w ∧
   (a64_enc_add64 rd rn rm && 0xFC000000w) ≠ 0x94000000w ∧
   (a64_enc_add64 rd rn rm && 0x9F000000w) ≠ 0x10000000w ∧
   (a64_enc_add64 rd rn rm && 0x7F000000w) ≠ 0x34000000w ∧
   (a64_enc_add64 rd rn rm && 0x7F000000w) ≠ 0x35000000w ∧
   (a64_enc_add64 rd rn rm && 0x7F800000w) ≠ 0x52800000w ∧
   (a64_enc_add64 rd rn rm && 0x7F800000w) ≠ 0x72800000w ∧
   (a64_enc_add64 rd rn rm && 0x7FE00C00w) ≠ 0x1A800400w ∧
   (a64_enc_add64 rd rn rm && 0xBFC00000w) ≠ 0xB9400000w ∧
   (a64_enc_add64 rd rn rm && 0xBFC00000w) ≠ 0xB9000000w ∧
   (a64_enc_add64 rd rn rm && 0x7FE0FC00w) = 0x0B000000w’ by
    (simp[a64_enc_add64_def] >> BBLAST_TAC) >>
  gs[] >> simp[a64_enc_add64_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_sub64:
  ∀rd rn rm. a64_decode (a64_enc_sub64 rd rn rm) = SOME (A64AluReg T A64Sub rd rn rm)
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(a64_enc_sub64 rd rn rm && 0xFFFFFC1Fw) ≠ 0xD65F0000w ∧
   (a64_enc_sub64 rd rn rm && 0xFC000000w) ≠ 0x14000000w ∧
   (a64_enc_sub64 rd rn rm && 0xFC000000w) ≠ 0x94000000w ∧
   (a64_enc_sub64 rd rn rm && 0x9F000000w) ≠ 0x10000000w ∧
   (a64_enc_sub64 rd rn rm && 0x7F000000w) ≠ 0x34000000w ∧
   (a64_enc_sub64 rd rn rm && 0x7F000000w) ≠ 0x35000000w ∧
   (a64_enc_sub64 rd rn rm && 0x7F800000w) ≠ 0x52800000w ∧
   (a64_enc_sub64 rd rn rm && 0x7F800000w) ≠ 0x72800000w ∧
   (a64_enc_sub64 rd rn rm && 0x7FE00C00w) ≠ 0x1A800400w ∧
   (a64_enc_sub64 rd rn rm && 0xBFC00000w) ≠ 0xB9400000w ∧
   (a64_enc_sub64 rd rn rm && 0xBFC00000w) ≠ 0xB9000000w ∧
   (a64_enc_sub64 rd rn rm && 0x7FE0FC00w) ≠ 0x0B000000w ∧
   (a64_enc_sub64 rd rn rm && 0x7FE0FC00w) = 0x4B000000w’ by
    (simp[a64_enc_sub64_def] >> BBLAST_TAC) >>
  gs[] >> simp[a64_enc_sub64_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_orr64:
  ∀rd rn rm. a64_decode (a64_enc_orr64 rd rn rm) = SOME (A64AluReg T A64Orr rd rn rm)
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(a64_enc_orr64 rd rn rm && 0xFFFFFC1Fw) ≠ 0xD65F0000w ∧
   (a64_enc_orr64 rd rn rm && 0xFC000000w) ≠ 0x14000000w ∧
   (a64_enc_orr64 rd rn rm && 0xFC000000w) ≠ 0x94000000w ∧
   (a64_enc_orr64 rd rn rm && 0x9F000000w) ≠ 0x10000000w ∧
   (a64_enc_orr64 rd rn rm && 0x7F000000w) ≠ 0x34000000w ∧
   (a64_enc_orr64 rd rn rm && 0x7F000000w) ≠ 0x35000000w ∧
   (a64_enc_orr64 rd rn rm && 0x7F800000w) ≠ 0x52800000w ∧
   (a64_enc_orr64 rd rn rm && 0x7F800000w) ≠ 0x72800000w ∧
   (a64_enc_orr64 rd rn rm && 0x7FE00C00w) ≠ 0x1A800400w ∧
   (a64_enc_orr64 rd rn rm && 0xBFC00000w) ≠ 0xB9400000w ∧
   (a64_enc_orr64 rd rn rm && 0xBFC00000w) ≠ 0xB9000000w ∧
   (a64_enc_orr64 rd rn rm && 0x7FE0FC00w) ≠ 0x0B000000w ∧
   (a64_enc_orr64 rd rn rm && 0x7FE0FC00w) ≠ 0x4B000000w ∧
   (a64_enc_orr64 rd rn rm && 0x7FE0FC00w) ≠ 0x6B000000w ∧
   (a64_enc_orr64 rd rn rm && 0x7FE0FC00w) ≠ 0x0A000000w ∧
   (a64_enc_orr64 rd rn rm && 0x7FE0FC00w) = 0x2A000000w’ by
    (simp[a64_enc_orr64_def] >> BBLAST_TAC) >>
  gs[] >> simp[a64_enc_orr64_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_mul64:
  ∀rd rn rm. a64_decode (a64_enc_mul64 rd rn rm) = SOME (A64AluReg T A64Mul rd rn rm)
Proof
  rpt strip_tac >> simp[a64_decode_def] >>
  ‘(a64_enc_mul64 rd rn rm && 0xFFFFFC1Fw) ≠ 0xD65F0000w ∧
   (a64_enc_mul64 rd rn rm && 0xFC000000w) ≠ 0x14000000w ∧
   (a64_enc_mul64 rd rn rm && 0xFC000000w) ≠ 0x94000000w ∧
   (a64_enc_mul64 rd rn rm && 0x9F000000w) ≠ 0x10000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7F000000w) ≠ 0x34000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7F000000w) ≠ 0x35000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7F800000w) ≠ 0x52800000w ∧
   (a64_enc_mul64 rd rn rm && 0x7F800000w) ≠ 0x72800000w ∧
   (a64_enc_mul64 rd rn rm && 0x7FE00C00w) ≠ 0x1A800400w ∧
   (a64_enc_mul64 rd rn rm && 0xBFC00000w) ≠ 0xB9400000w ∧
   (a64_enc_mul64 rd rn rm && 0xBFC00000w) ≠ 0xB9000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7FE0FC00w) ≠ 0x0B000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7FE0FC00w) ≠ 0x4B000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7FE0FC00w) ≠ 0x6B000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7FE0FC00w) ≠ 0x0A000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7FE0FC00w) ≠ 0x2A000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7FE0FC00w) ≠ 0x4A000000w ∧
   (a64_enc_mul64 rd rn rm && 0x7FE0FC00w) = 0x1B007C00w’ by
    (simp[a64_enc_mul64_def] >> BBLAST_TAC) >>
  gs[] >> simp[a64_enc_mul64_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_lslv64:
  ∀rd rn rm. a64_decode (a64_enc_lslv64 rd rn rm) = SOME (A64AluReg T A64Lslv rd rn rm)
Proof
  rpt strip_tac >> simp[a64_decode_def, a64_decode_dp2_op_def] >>
  ‘(a64_enc_lslv64 rd rn rm && 0xFFFFFC1Fw) ≠ 0xD65F0000w ∧
   (a64_enc_lslv64 rd rn rm && 0xFC000000w) ≠ 0x14000000w ∧
   (a64_enc_lslv64 rd rn rm && 0xFC000000w) ≠ 0x94000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x9F000000w) ≠ 0x10000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7F000000w) ≠ 0x34000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7F000000w) ≠ 0x35000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7F800000w) ≠ 0x52800000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7F800000w) ≠ 0x72800000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE00C00w) ≠ 0x1A800400w ∧
   (a64_enc_lslv64 rd rn rm && 0xBFC00000w) ≠ 0xB9400000w ∧
   (a64_enc_lslv64 rd rn rm && 0xBFC00000w) ≠ 0xB9000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE0FC00w) ≠ 0x0B000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE0FC00w) ≠ 0x4B000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE0FC00w) ≠ 0x6B000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE0FC00w) ≠ 0x0A000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE0FC00w) ≠ 0x2A000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE0FC00w) ≠ 0x4A000000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE0FC00w) ≠ 0x1B007C00w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE08000w) ≠ 0x1B008000w ∧
   (a64_enc_lslv64 rd rn rm && 0x7FE00000w) = 0x1AC00000w’ by
    (simp[a64_enc_lslv64_def] >> BBLAST_TAC) >>
  gs[] >> simp[a64_enc_lslv64_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_lsrv64:
  ∀rd rn rm. a64_decode (a64_enc_lsrv64 rd rn rm) = SOME (A64AluReg T A64Lsrv rd rn rm)
Proof
  rpt strip_tac >> simp[a64_decode_def, a64_decode_dp2_op_def] >>
  ‘(a64_enc_lsrv64 rd rn rm && 0xFFFFFC1Fw) ≠ 0xD65F0000w ∧
   (a64_enc_lsrv64 rd rn rm && 0xFC000000w) ≠ 0x14000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0xFC000000w) ≠ 0x94000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x9F000000w) ≠ 0x10000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7F000000w) ≠ 0x34000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7F000000w) ≠ 0x35000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7F800000w) ≠ 0x52800000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7F800000w) ≠ 0x72800000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE00C00w) ≠ 0x1A800400w ∧
   (a64_enc_lsrv64 rd rn rm && 0xBFC00000w) ≠ 0xB9400000w ∧
   (a64_enc_lsrv64 rd rn rm && 0xBFC00000w) ≠ 0xB9000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x0B000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x4B000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x6B000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x0A000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x2A000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x4A000000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x1B007C00w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE08000w) ≠ 0x1B008000w ∧
   (a64_enc_lsrv64 rd rn rm && 0x7FE00000w) = 0x1AC00000w’ by
    (simp[a64_enc_lsrv64_def] >> BBLAST_TAC) >>
  gs[] >> simp[a64_enc_lsrv64_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_asrv64:
  ∀rd rn rm. a64_decode (a64_enc_asrv64 rd rn rm) = SOME (A64AluReg T A64Asrv rd rn rm)
Proof
  rpt strip_tac >> simp[a64_decode_def, a64_decode_dp2_op_def] >>
  ‘(a64_enc_asrv64 rd rn rm && 0xFFFFFC1Fw) ≠ 0xD65F0000w ∧
   (a64_enc_asrv64 rd rn rm && 0xFC000000w) ≠ 0x14000000w ∧
   (a64_enc_asrv64 rd rn rm && 0xFC000000w) ≠ 0x94000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x9F000000w) ≠ 0x10000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7F000000w) ≠ 0x34000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7F000000w) ≠ 0x35000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7F800000w) ≠ 0x52800000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7F800000w) ≠ 0x72800000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE00C00w) ≠ 0x1A800400w ∧
   (a64_enc_asrv64 rd rn rm && 0xBFC00000w) ≠ 0xB9400000w ∧
   (a64_enc_asrv64 rd rn rm && 0xBFC00000w) ≠ 0xB9000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x0B000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x4B000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x6B000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x0A000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x2A000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x4A000000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE0FC00w) ≠ 0x1B007C00w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE08000w) ≠ 0x1B008000w ∧
   (a64_enc_asrv64 rd rn rm && 0x7FE00000w) = 0x1AC00000w’ by
    (simp[a64_enc_asrv64_def] >> BBLAST_TAC) >>
  gs[] >> simp[a64_enc_asrv64_def] >> BBLAST_TAC
QED

Theorem decode_a64_enc_ret30:
  a64_decode a64_enc_ret30 = SOME (A64Ret 30w)
Proof
  simp[a64_enc_ret30_def, decode_enc_ret]
QED

(* --- Tagged 62-bit fixnum and little-endian memory lemmas --- *)

Theorem vfix_eq_mul4:
  ∀a:word64. vfix a = a * 4w
Proof
  Cases >> simp[vfix_def, word_lsl_n2w, word_mul_n2w]
QED

Theorem vfix_add:
  ∀a b:word64. vfix a + vfix b = vfix (a + b)
Proof
  simp[vfix_eq_mul4, WORD_RIGHT_ADD_DISTRIB]
QED

Theorem vfix_sub:
  ∀a b:word64. vfix a - vfix b = vfix (a - b)
Proof
  simp[vfix_eq_mul4, WORD_RIGHT_SUB_DISTRIB]
QED

Theorem movk64_build_word:
  ∀w:word64.
    a64_movk_val T
      (a64_movk_val T
        (a64_movk_val T (w2w ((15 >< 0) w : word16) : word64) ((31 >< 16) w) 1w)
        ((47 >< 32) w) 2w)
      ((63 >< 48) w) 3w = w
Proof
  simp[a64_movk_val_def] >> BBLAST_TAC
QED

Theorem aligned8_add_lt8_neq:
  ∀(p q:word64) (i j:num).
    aligned8 p ∧ aligned8 q ∧ p ≠ q ∧ i < 8 ∧ j < 8 ⇒
    p + n2w i ≠ q + n2w j
Proof
  rpt strip_tac >>
  ‘∀x:word64. (x && 7w) = 0w ⇒
     ((x + 0w) && 7w) = 0w ∧ ((x + 1w) && 7w) = 1w ∧
     ((x + 2w) && 7w) = 2w ∧ ((x + 3w) && 7w) = 3w ∧
     ((x + 4w) && 7w) = 4w ∧ ((x + 5w) && 7w) = 5w ∧
     ((x + 6w) && 7w) = 6w ∧ ((x + 7w) && 7w) = 7w’ by BBLAST_TAC >>
  fs[aligned8_def] >>
  ‘((p + n2w i) && 7w) = n2w i’ by
    (‘i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7’ by decide_tac >>
     gvs[]) >>
  ‘((q + n2w j) && 7w) = n2w j’ by
    (‘j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7’ by decide_tac >>
     gvs[]) >>
  ‘n2w i = (n2w j : word64)’ by
    (qpat_x_assum ‘p + n2w i = q + n2w j’ (mp_tac o AP_TERM “λx:word64. x && 7w”) >>
     simp[]) >>
  ‘i = j’ by
    (qpat_x_assum ‘n2w i = (n2w j : word64)’ (mp_tac o AP_TERM “w2n : word64 -> num”) >>
     simp[w2n_n2w, dimword_64, LESS_MOD]) >>
  gvs[WORD_EQ_ADD_RCANCEL]
QED

Theorem a64_store_le_8:
  ∀mem (a:word64) (v:word64).
    a64_store_le mem a v 8 =
      ((a + 7w =+ w2w (v >>> 56))
      ((a + 6w =+ w2w (v >>> 48))
      ((a + 5w =+ w2w (v >>> 40))
      ((a + 4w =+ w2w (v >>> 32))
      ((a + 3w =+ w2w (v >>> 24))
      ((a + 2w =+ w2w (v >>> 16))
      ((a + 1w =+ w2w (v >>> 8))
      ((a =+ w2w v) mem))))))))
Proof
  rpt strip_tac >>
  simp[Once a64_store_le_def] >> simp[Once a64_store_le_def] >>
  simp[Once a64_store_le_def] >> simp[Once a64_store_le_def] >>
  simp[Once a64_store_le_def] >> simp[Once a64_store_le_def] >>
  simp[Once a64_store_le_def] >> simp[Once a64_store_le_def] >>
  simp[Once a64_store_le_def] >>
  simp[GSYM WORD_ADD_ASSOC, word_add_n2w, LSR_ADD]
QED

Theorem a64_load_le_8:
  ∀mem (a:word64).
    a64_load_le mem a 8 =
      w2w (mem a) ||
      ((w2w (mem (a + 1w)) ||
        ((w2w (mem (a + 2w)) ||
          ((w2w (mem (a + 3w)) ||
            ((w2w (mem (a + 4w)) ||
              ((w2w (mem (a + 5w)) ||
                ((w2w (mem (a + 6w)) ||
                  ((w2w (mem (a + 7w)) || 0w) << 8)) << 8)) << 8)) << 8)) << 8)) << 8)) << 8)
Proof
  rpt strip_tac >>
  simp[Once a64_load_le_def] >> simp[Once a64_load_le_def] >>
  simp[Once a64_load_le_def] >> simp[Once a64_load_le_def] >>
  simp[Once a64_load_le_def] >> simp[Once a64_load_le_def] >>
  simp[Once a64_load_le_def] >> simp[Once a64_load_le_def] >>
  simp[Once a64_load_le_def] >>
  simp[GSYM WORD_ADD_ASSOC, word_add_n2w]
QED

Theorem read_u64_write_u64:
  ∀mem addr v. read_u64 (write_u64 mem addr v) addr = v
Proof
  rpt strip_tac >>
  simp[read_u64_def, write_u64_def, a64_store_le_8, a64_load_le_8,
       APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL, n2w_11] >>
  ‘∀k:word64. addr + k = addr ⇔ k = 0w’ by
    (gen_tac >> ONCE_REWRITE_TAC[GSYM WORD_ADD_0] >> simp[WORD_EQ_ADD_LCANCEL]) >>
  simp[] >>
  BBLAST_TAC
QED

Theorem read_u64_write_u64_other:
  ∀mem p q v. aligned8 p ∧ aligned8 q ∧ p ≠ q ⇒
    read_u64 (write_u64 mem p v) q = read_u64 mem q
Proof
  rpt strip_tac >>
  ‘∀i j. i < 8 ∧ j < 8 ⇒ q + n2w i ≠ p + n2w j’ by
    metis_tac[aligned8_add_lt8_neq] >>
  ‘∀k. k < 8 ⇒ q ≠ p + n2w k ∧ q + n2w k ≠ p’ by
    metis_tac[WORD_ADD_0, DECIDE “0n < 8”] >>
  simp[read_u64_def, write_u64_def, a64_store_le_8, a64_load_le_8,
       APPLY_UPDATE_THM]
QED

(* --- Small register-index and state-relation helper lemmas --- *)

Theorem n2w5_lt16_neq31:
  ∀r. r < 16 ⇒ (n2w r : word5) ≠ 31w
Proof
  rpt strip_tac >>
  qpat_x_assum ‘(n2w r : word5) = 31w’ (mp_tac o AP_TERM “w2n : word5 -> num”) >>
  simp[w2n_n2w]
QED

Theorem n2w5_lt16_neq_scratch:
  ∀r. r < 16 ⇒
    (n2w r : word5) ≠ 16w ∧ (n2w r : word5) ≠ 17w ∧
    (n2w r : word5) ≠ 18w ∧ (n2w r : word5) ≠ 30w
Proof
  rpt strip_tac >>
  pop_assum (mp_tac o AP_TERM “w2n : word5 -> num”) >>
  simp[w2n_n2w]
QED

Theorem n2w5_lt16_inj:
  ∀r1 r2. r1 < 16 ∧ r2 < 16 ⇒ ((n2w r1 : word5) = n2w r2 ⇔ r1 = r2)
Proof
  rpt strip_tac >> eq_tac >> simp[] >> disch_tac >>
  pop_assum (mp_tac o AP_TERM “w2n : word5 -> num”) >>
  simp[w2n_n2w]
QED

Theorem arm64_state_rel_update:
  ∀bc a64 rd v.
    arm64_state_rel bc a64 ∧ rd < 16 ⇒
    arm64_state_rel
      (bc with <| pc := bc.pc + 1; regs := (rd =+ v) bc.regs |>)
      (a64 with <| regs := (n2w rd =+ v) a64.regs; pc := a64.pc + 4w |>)
Proof
  rw[arm64_state_rel_def, APPLY_UPDATE_THM] >>
  ‘(n2w r = (n2w rd : word5)) ⇔ r = rd’ by (irule n2w5_lt16_inj >> simp[]) >>
  rw[]
QED

(* --- Per-instruction / per-block ARM64 simulation theorems --- *)

Theorem arm64_mov_refines:
  ∀code bc s rd rs v.
    bc.pc < LENGTH code ∧ EL bc.pc code = BcMov rd rs ∧
    rd < 16 ∧ rs < 16 ∧
    val_rel bc.heap (bc.regs rs) v ∧
    arm64_state_rel bc s ⇒
    ∃bc' s'.
      bc_step code bc = SOME (INL bc') ∧
      a64_step s (THE (a64_decode (EL 0 (a64_emit_mov rd rs)))) = s' ∧
      a64_decode (EL 0 (a64_emit_mov rd rs)) = SOME (A64AluReg T A64Orr (n2w rd) 31w (n2w rs)) ∧
      s'.pc = s.pc + 4w ∧
      s'.mem = s.mem ∧
      arm64_state_rel bc' s' ∧
      val_rel bc'.heap (bc'.regs rd) v
Proof
  rpt strip_tac >>
  qabbrev_tac ‘bc' = bc with <| pc := bc.pc + 1; regs := (rd =+ bc.regs rs) bc.regs |>’ >>
  ‘bc_step code bc = SOME (INL bc')’ by
    (simp[bc_step_def, Abbr ‘bc'’] >> ‘¬(bc.pc ≥ LENGTH code)’ by decide_tac >> simp[]) >>
  ‘s.regs (n2w rs) = bc.regs rs’ by fs[arm64_state_rel_def] >>
  simp[a64_emit_mov_def, a64_enc_mov64_def, decode_a64_enc_orr64, a64_step_def,
       a64_write_sized_def, a64_write_reg_def, a64_read_reg_def, n2w5_lt16_neq31,
       Abbr ‘bc'’, APPLY_UPDATE_THM] >>
  irule arm64_state_rel_update >> simp[]
QED

Theorem arm64_lit_fix_refines:
  ∀code bc s rd n.
    bc.pc < LENGTH code ∧ EL bc.pc code = BcLitFix rd n ∧
    rd < 16 ∧ fix_fits n ∧
    arm64_state_rel bc s ⇒
    ∃bc' s1 s2 s3 s'.
      bc_step code bc = SOME (INL bc') ∧
      (let ws = a64_emit_lit_fix rd n in
         s1 = a64_step s  (THE (a64_decode (EL 0 ws))) ∧
         s2 = a64_step s1 (THE (a64_decode (EL 1 ws))) ∧
         s3 = a64_step s2 (THE (a64_decode (EL 2 ws))) ∧
         s' = a64_step s3 (THE (a64_decode (EL 3 ws))) ∧
         (∀i. i < 4 ⇒ IS_SOME (a64_decode (EL i ws)))) ∧
      s'.pc = s.pc + 16w ∧
      s'.mem = s.mem ∧
      s'.regs (n2w rd) = vfix n ∧
      arm64_state_rel bc' s' ∧
      val_rel bc'.heap (bc'.regs rd) (VNum (NInt (w2i n)))
Proof
  rpt strip_tac >>
  qabbrev_tac ‘bc' = bc with <| pc := bc.pc + 1; regs := (rd =+ vfix n) bc.regs |>’ >>
  ‘bc_step code bc = SOME (INL bc')’ by
    (simp[bc_step_def, Abbr ‘bc'’] >> ‘¬(bc.pc ≥ LENGTH code)’ by decide_tac >> simp[]) >>
  ‘(n2w rd : word5) ≠ 31w’ by (irule n2w5_lt16_neq31 >> simp[]) >>
  simp[a64_emit_lit_fix_def, a64_emit_lit64_def, LET_THM,
       decode_a64_enc_movz64, decode_a64_enc_movk64] >>
  rpt conj_tac
  >- (rpt strip_tac >> ‘i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3’ by decide_tac >>
      gvs[decode_a64_enc_movz64, decode_a64_enc_movk64])
  >- simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
          APPLY_UPDATE_THM, movk64_build_word, GSYM WORD_ADD_ASSOC]
  >- simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def]
  >- simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
          APPLY_UPDATE_THM, movk64_build_word]
  >- (simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
           APPLY_UPDATE_THM, movk64_build_word, Abbr ‘bc'’] >>
      rw[arm64_state_rel_def, APPLY_UPDATE_THM]
      >- (‘(n2w r = (n2w rd : word5)) ⇔ r = rd’ by (irule n2w5_lt16_inj >> simp[]) >>
          fs[arm64_state_rel_def] >> rw[])
      >- fs[arm64_state_rel_def])
  >- simp[Abbr ‘bc'’, APPLY_UPDATE_THM, val_rel_fixnum]
QED

Theorem arm64_add_fix_refines:
  ∀code bc s rd r1 r2 a b.
    bc.pc < LENGTH code ∧ EL bc.pc code = BcAddFix rd r1 r2 ∧
    rd < 16 ∧ r1 < 16 ∧ r2 < 16 ∧
    bc.regs r1 = vfix a ∧ bc.regs r2 = vfix b ∧
    fix_fits a ∧ fix_fits b ∧ fix_fits (a + b) ∧
    arm64_state_rel bc s ⇒
    ∃bc' s'.
      bc_step code bc = SOME (INL bc') ∧
      a64_decode (EL 0 (a64_emit_add_fix rd r1 r2)) =
        SOME (A64AluReg T A64Add (n2w rd) (n2w r1) (n2w r2)) ∧
      a64_step s (THE (a64_decode (EL 0 (a64_emit_add_fix rd r1 r2)))) = s' ∧
      s'.pc = s.pc + 4w ∧
      s'.mem = s.mem ∧
      s'.regs (n2w rd) = vfix (a + b) ∧
      arm64_state_rel bc' s' ∧
      val_rel bc'.heap (bc'.regs rd) (VNum (NInt (w2i a + w2i b)))
Proof
  rpt strip_tac >>
  qabbrev_tac ‘bc' = bc with <| pc := bc.pc + 1; regs := (rd =+ vfix (a + b)) bc.regs |>’ >>
  ‘bc_step code bc = SOME (INL bc')’ by
    (qunabbrev_tac ‘bc'’ >>
     gvs[bc_step_def, fix_is_fix, fix_fits_fixval_fix] >>
     ‘¬(bc.pc ≥ LENGTH code)’ by decide_tac >> gvs[]) >>
  ‘s.regs (n2w r1) = vfix a ∧ s.regs (n2w r2) = vfix b’ by fs[arm64_state_rel_def] >>
  ‘w2i (a + b) = w2i a + w2i b’ by (irule fix_fits_add_w2i >> simp[]) >>
  simp[a64_emit_add_fix_def, decode_a64_enc_add64, a64_step_def,
       a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
       n2w5_lt16_neq31, vfix_add, APPLY_UPDATE_THM] >>
  rpt conj_tac
  >- (simp[Abbr ‘bc'’] >>
      rw[arm64_state_rel_def, APPLY_UPDATE_THM]
      >- (‘(n2w r = (n2w rd : word5)) ⇔ r = rd’ by (irule n2w5_lt16_inj >> simp[]) >>
          fs[arm64_state_rel_def] >> rw[])
      >- fs[arm64_state_rel_def])
  >- (‘val_rel bc.heap (vfix (a + b)) (VNum (NInt (w2i (a + b))))’ by
        (irule val_rel_fixnum >> simp[]) >>
      gvs[Abbr ‘bc'’, APPLY_UPDATE_THM])
QED

Theorem arm64_sub_fix_refines:
  ∀code bc s rd r1 r2 a b.
    bc.pc < LENGTH code ∧ EL bc.pc code = BcSubFix rd r1 r2 ∧
    rd < 16 ∧ r1 < 16 ∧ r2 < 16 ∧
    bc.regs r1 = vfix a ∧ bc.regs r2 = vfix b ∧
    fix_fits a ∧ fix_fits b ∧ fix_fits (a - b) ∧
    arm64_state_rel bc s ⇒
    ∃bc' s'.
      bc_step code bc = SOME (INL bc') ∧
      a64_decode (EL 0 (a64_emit_sub_fix rd r1 r2)) =
        SOME (A64AluReg T A64Sub (n2w rd) (n2w r1) (n2w r2)) ∧
      a64_step s (THE (a64_decode (EL 0 (a64_emit_sub_fix rd r1 r2)))) = s' ∧
      s'.pc = s.pc + 4w ∧
      s'.mem = s.mem ∧
      s'.regs (n2w rd) = vfix (a - b) ∧
      arm64_state_rel bc' s' ∧
      val_rel bc'.heap (bc'.regs rd) (VNum (NInt (w2i a - w2i b)))
Proof
  rpt strip_tac >>
  qabbrev_tac ‘bc' = bc with <| pc := bc.pc + 1; regs := (rd =+ vfix (a - b)) bc.regs |>’ >>
  ‘bc_step code bc = SOME (INL bc')’ by
    (qunabbrev_tac ‘bc'’ >>
     gvs[bc_step_def, fix_is_fix, fix_fits_fixval_fix] >>
     ‘¬(bc.pc ≥ LENGTH code)’ by decide_tac >> gvs[]) >>
  ‘s.regs (n2w r1) = vfix a ∧ s.regs (n2w r2) = vfix b’ by fs[arm64_state_rel_def] >>
  ‘w2i (a - b) = w2i a - w2i b’ by (irule fix_fits_sub_w2i >> simp[]) >>
  simp[a64_emit_sub_fix_def, decode_a64_enc_sub64, a64_step_def,
       a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
       n2w5_lt16_neq31, vfix_sub, APPLY_UPDATE_THM] >>
  rpt conj_tac
  >- (simp[Abbr ‘bc'’] >>
      rw[arm64_state_rel_def, APPLY_UPDATE_THM]
      >- (‘(n2w r = (n2w rd : word5)) ⇔ r = rd’ by (irule n2w5_lt16_inj >> simp[]) >>
          fs[arm64_state_rel_def] >> rw[])
      >- fs[arm64_state_rel_def])
  >- (‘val_rel bc.heap (vfix (a - b)) (VNum (NInt (w2i (a - b))))’ by
        (irule val_rel_fixnum >> simp[]) >>
      gvs[Abbr ‘bc'’, APPLY_UPDATE_THM])
QED

Theorem arm64_mul_fix_refines:
  ∀code bc s rd r1 r2 a b.
    bc.pc < LENGTH code ∧ EL bc.pc code = BcMulFix rd r1 r2 ∧
    rd < 16 ∧ r1 < 16 ∧ r2 < 16 ∧
    bc.regs r1 = vfix a ∧ bc.regs r2 = vfix b ∧
    fix_fits a ∧ fix_fits b ∧ fix_fits (a * b) ∧
    w2i (a * b) = w2i a * w2i b ∧
    arm64_state_rel bc s ⇒
    ∃bc' s1 s2 s3 s4 s'.
      bc_step code bc = SOME (INL bc') ∧
      (let ws = a64_emit_mul_fix rd r1 r2 in
         s1 = a64_step s  (THE (a64_decode (EL 0 ws))) ∧
         s2 = a64_step s1 (THE (a64_decode (EL 1 ws))) ∧
         s3 = a64_step s2 (THE (a64_decode (EL 2 ws))) ∧
         s4 = a64_step s3 (THE (a64_decode (EL 3 ws))) ∧
         s' = a64_step s4 (THE (a64_decode (EL 4 ws))) ∧
         (∀i. i < 5 ⇒ IS_SOME (a64_decode (EL i ws)))) ∧
      s'.pc = s.pc + 20w ∧
      s'.mem = s.mem ∧
      s'.regs (n2w rd) = vfix (a * b) ∧
      arm64_state_rel bc' s' ∧
      val_rel bc'.heap (bc'.regs rd) (VNum (NInt (w2i a * w2i b)))
Proof
  rpt strip_tac >>
  qabbrev_tac ‘bc' = bc with <| pc := bc.pc + 1; regs := (rd =+ vfix (a * b)) bc.regs |>’ >>
  ‘bc_step code bc = SOME (INL bc')’ by
    (qunabbrev_tac ‘bc'’ >>
     gvs[bc_step_def, fix_is_fix, fix_fits_fixval_fix] >>
     ‘¬(bc.pc ≥ LENGTH code)’ by decide_tac >> gvs[]) >>
  ‘s.regs (n2w r1) = vfix a ∧ s.regs (n2w r2) = vfix b’ by fs[arm64_state_rel_def] >>
  ‘(n2w rd : word5) ≠ 31w ∧ (n2w r1 : word5) ≠ 31w ∧ (n2w r2 : word5) ≠ 31w’ by
    simp[n2w5_lt16_neq31] >>
  ‘(n2w r1 : word5) ≠ 16w ∧ (n2w r2 : word5) ≠ 16w ∧ (n2w r2 : word5) ≠ 17w ∧
   (n2w rd : word5) ≠ 16w’ by
    (imp_res_tac n2w5_lt16_neq_scratch >> simp[]) >>
  simp[a64_emit_mul_fix_def, LET_THM,
       decode_a64_enc_movz64, decode_a64_enc_asrv64, decode_a64_enc_mul64,
       decode_a64_enc_lslv64] >>
  rpt conj_tac
  >- (rpt strip_tac >> ‘i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4’ by decide_tac >>
      gvs[decode_a64_enc_movz64, decode_a64_enc_asrv64, decode_a64_enc_mul64,
          decode_a64_enc_lslv64])
  >- (simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
           APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, GSYM vfixval_def, GSYM vfix_def,
           fix_fits_fixval_fix])
  >- simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def]
  >- simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
          APPLY_UPDATE_THM, GSYM vfixval_def, GSYM vfix_def, fix_fits_fixval_fix]
  >- (simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
           APPLY_UPDATE_THM, GSYM vfixval_def, GSYM vfix_def, fix_fits_fixval_fix,
           Abbr ‘bc'’] >>
      simp[arm64_state_rel_def] >> rpt strip_tac >>
      simp[APPLY_UPDATE_THM, n2w5_lt16_inj, n2w5_lt16_neq_scratch] >>
      rw[] >> fs[arm64_state_rel_def])
  >- (‘val_rel bc.heap (vfix (a * b)) (VNum (NInt (w2i (a * b))))’ by
        (irule val_rel_fixnum >> simp[]) >>
      gvs[Abbr ‘bc'’, APPLY_UPDATE_THM])
QED

Theorem arm64_hd_refines:
  ∀code bc s rd rs va vd.
    bc.pc < LENGTH code ∧ EL bc.pc code = BcHd rd rs ∧
    rd < 16 ∧ rs < 16 ∧
    vtag (bc.regs rs) = TAG_PAIR ∧
    bc.heap.mem (vptr (bc.regs rs)) ≠ VM_FORWARD ∧
    val_rel bc.heap (bc.regs rs) (VCons va vd) ∧
    arm64_state_rel bc s ⇒
    ∃bc' s1 s2 s3 s'.
      bc_step code bc = SOME (INL bc') ∧
      (let ws = a64_emit_hd rd rs in
         s1 = a64_step s  (THE (a64_decode (EL 0 ws))) ∧
         s2 = a64_step s1 (THE (a64_decode (EL 1 ws))) ∧
         s3 = a64_step s2 (THE (a64_decode (EL 2 ws))) ∧
         s' = a64_step s3 (THE (a64_decode (EL 3 ws))) ∧
         (∀i. i < 4 ⇒ IS_SOME (a64_decode (EL i ws)))) ∧
      s'.pc = s.pc + 16w ∧
      s'.mem = s.mem ∧
      s'.regs (n2w rd) = bc.heap.mem (vptr (bc.regs rs)) ∧
      arm64_state_rel bc' s' ∧
      val_rel bc'.heap (bc'.regs rd) va
Proof
  rpt strip_tac >>
  qabbrev_tac ‘bc' = bc with <| pc := bc.pc + 1; regs := (rd =+ bc.heap.mem (vptr (bc.regs rs))) bc.regs |>’ >>
  ‘bc_step code bc = SOME (INL bc')’ by
    (simp[bc_step_def, Abbr ‘bc'’] >> ‘¬(bc.pc ≥ LENGTH code)’ by decide_tac >> simp[]) >>
  ‘val_rel bc'.heap (bc'.regs rd) va’ by
    (drule_all bc_hd_refines >> strip_tac >> gvs[]) >>
  ‘s.regs (n2w rs) = bc.regs rs’ by fs[arm64_state_rel_def] >>
  ‘(n2w rd : word5) ≠ 31w ∧ (n2w rs : word5) ≠ 31w’ by simp[n2w5_lt16_neq31] >>
  ‘(n2w rs : word5) ≠ 16w ∧ (n2w rd : word5) ≠ 16w ∧ (n2w rd : word5) ≠ 17w’ by
    (imp_res_tac n2w5_lt16_neq_scratch >> simp[]) >>
  ‘aligned8 (vptr (bc.regs rs))’ by simp[aligned8_def, ptr_aligned] >>
  ‘read_u64 s.mem (vptr (bc.regs rs)) = bc.heap.mem (vptr (bc.regs rs))’ by
    fs[arm64_state_rel_def] >>
  simp[a64_emit_hd_def, LET_THM,
       decode_a64_enc_movz64, decode_a64_enc_lsrv64, decode_a64_enc_lslv64,
       decode_a64_enc_ldr64] >>
  rpt conj_tac
  >- (rpt strip_tac >> ‘i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3’ by decide_tac >>
      gvs[decode_a64_enc_movz64, decode_a64_enc_lsrv64, decode_a64_enc_lslv64,
          decode_a64_enc_ldr64])
  >- (simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
           a64_read_base_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC,
           GSYM vptr_def, GSYM read_u64_def])
  >- simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
          a64_read_base_def]
  >- simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
          a64_read_base_def, APPLY_UPDATE_THM, GSYM vptr_def, GSYM read_u64_def]
  >- (simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
           a64_read_base_def, APPLY_UPDATE_THM, GSYM vptr_def, GSYM read_u64_def,
           Abbr ‘bc'’] >>
      simp[arm64_state_rel_def] >> rpt strip_tac >>
      simp[APPLY_UPDATE_THM, n2w5_lt16_inj, n2w5_lt16_neq_scratch] >>
      rw[] >> fs[arm64_state_rel_def])
QED

Theorem arm64_ret_refines:
  ∀code bc s rs.
    bc.pc < LENGTH code ∧ EL bc.pc code = BcRet rs ∧
    rs < 16 ∧
    arm64_state_rel bc s ⇒
    ∃s'.
      bc_step code bc = SOME (INR (bc.regs rs)) ∧
      a64_run_words 2 (a64_emit_ret rs) s = SOME s' ∧
      s'.pc = s.regs 30w ∧
      s'.mem = s.mem ∧
      s'.regs 0w = bc.regs rs
Proof
  rpt strip_tac >>
  ‘s.regs (n2w rs) = bc.regs rs’ by fs[arm64_state_rel_def] >>
  ‘(n2w rs : word5) ≠ 31w ∧ (n2w rs : word5) ≠ 30w’ by
    (simp[n2w5_lt16_neq31] >> imp_res_tac n2w5_lt16_neq_scratch >> simp[]) >>
  simp[bc_step_def, a64_run_words_def, a64_emit_ret_def] >>
  PURE_REWRITE_TAC[numLib.num_CONV “2n”, numLib.num_CONV “1n”, a64_run_words_from_def] >>
  simp[LET_THM, decode_a64_enc_orr64, a64_enc_mov64_def, decode_a64_enc_ret30,
       a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def,
       APPLY_UPDATE_THM]
QED

val _ = export_theory ();
