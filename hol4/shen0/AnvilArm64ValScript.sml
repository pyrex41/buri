(* End-to-end ARM64 machine-code translation validation theorems composing
   buriShen0Arm64Jit (a64_decode + a64_step over concrete word32 buffers) with
   buriShen0Bytecode (bc_eval + kl_eval + val_rel). *)
open HolKernel Parse boolLib bossLib;
open wordsTheory integerTheory integer_wordTheory blastLib optionTheory listTheory
     arithmeticTheory combinTheory
     buriA64Theory buriShen0EncodeArmTheory buriShen0Arm64JitTheory
     buriShen0BytecodeTheory buriShen0HeapTheory buriShen0MemTheory buriShen0ValueTheory;

val _ = new_theory "AnvilArm64Val";

val _ = Feedback.set_trace "HolSatLib_warn" 0;

(* --- Concrete ARM64 word32 machine-code sequences --- *)

(* factor_fold: mul 5 x matching factor_fold_prog = [BcLitFix 1 5w; BcMulFix 2 1 0; BcRet 2].
   x0 = arg x / return value, x1 = vfix 5w, x2 = result, x16..x18 = scratch, x30 = LR. *)
Definition factor_fold_arm64_words_def:
  factor_fold_arm64_words : word32 list =
    a64_emit_lit_fix_u16 1 5w ++
    a64_emit_mul_fix 2 1 0 ++
    a64_emit_ret 2
End

(* factor_expr: mul a (add b c) matching factor_expr_prog = [BcAddFix 3 1 2; BcMulFix 4 0 3; BcRet 4].
   x0 = a / return value, x1 = b, x2 = c, x3 = b+c, x4 = result, x16..x18 = scratch, x30 = LR. *)
Definition factor_expr_arm64_words_def:
  factor_expr_arm64_words : word32 list =
    a64_emit_add_fix 3 1 2 ++
    a64_emit_mul_fix 4 0 3 ++
    a64_emit_ret 4
End

(* handle_frame: (hd v) matching handle_frame_prog = [BcHd 1 0; BcRet 1].
   x0 = TAG_PAIR pointer / return value, x1 = car, x16..x17 = scratch, x30 = LR. *)
Definition handle_frame_arm64_words_def:
  handle_frame_arm64_words : word32 list =
    a64_emit_hd 1 0 ++
    a64_emit_ret 1
End

Theorem a64_run_step_nonret:
  ∀f base code st ins.
    ((st.pc - base) && 3w) = 0w ∧
    w2n ((st.pc - base) >>> 2) < LENGTH code ∧
    a64_decode (EL (w2n ((st.pc - base) >>> 2)) code) = SOME ins ∧
    (∀rn. ins ≠ A64Ret rn) ⇒
    a64_run_words_from (SUC f) base code st =
      a64_run_words_from f base code (a64_step st ins)
Proof
  rpt strip_tac >>
  simp[Once a64_run_words_from_def, LET_THM] >>
  ‘¬(w2n ((st.pc - base) >>> 2) ≥ LENGTH code)’ by decide_tac >>
  Cases_on ‘ins’ >> gvs[]
QED

Theorem a64_run_step_ret:
  ∀f base code st rn.
    ((st.pc - base) && 3w) = 0w ∧
    w2n ((st.pc - base) >>> 2) < LENGTH code ∧
    a64_decode (EL (w2n ((st.pc - base) >>> 2)) code) = SOME (A64Ret rn) ⇒
    a64_run_words_from (SUC f) base code st = SOME (a64_step st (A64Ret rn))
Proof
  rpt strip_tac >>
  simp[Once a64_run_words_from_def, LET_THM] >>
  ‘¬(w2n ((st.pc - base) >>> 2) ≥ LENGTH code)’ by decide_tac >>
  gvs[]
QED

Definition a64_step_all_def:
  a64_step_all (s:a64_state) [] = s ∧
  a64_step_all s (ins::rest) = a64_step_all (a64_step s ins) rest
End

Theorem n2w_4k_off:
  ∀(base:word64) k. k < 1024 ⇒
    (((base + n2w (4 * k)) - base) && 3w) = 0w ∧
    w2n (((base + n2w (4 * k)) - base) >>> 2) = k
Proof
  rpt strip_tac >>
  ‘(base + n2w (4 * k)) - base = n2w (4 * k)’ by simp[WORD_ADD_SUB] >>
  ‘(n2w (4 * k) : word64) = (n2w k : word64) << 2’ by
    simp[word_lsl_n2w, dimindex_64] >>
  ‘∀x:word64. x <+ 1024w ⇒ (3w && (x << 2)) = 0w ∧ ((x << 2) >>> 2) = x’ by BBLAST_TAC >>
  ‘(n2w k : word64) <+ 1024w’ by simp[WORD_LO, w2n_n2w, dimword_64] >>
  simp[w2n_n2w, dimword_64]
QED

Theorem a64_run_words_from_trace:
  ∀insns k base code st rn.
    k + LENGTH insns < 1024 ∧
    st.pc = base + n2w (4 * k) ∧
    (∀i. i < LENGTH insns ⇒
      k + i < LENGTH code ∧
      a64_decode (EL (k + i) code) = SOME (EL i insns) ∧
      (∀r. EL i insns ≠ A64Ret r) ∧
      (∀s0. (a64_step s0 (EL i insns)).pc = s0.pc + 4w)) ∧
    k + LENGTH insns < LENGTH code ∧
    a64_decode (EL (k + LENGTH insns) code) = SOME (A64Ret rn) ⇒
    a64_run_words_from (SUC (LENGTH insns)) base code st =
      SOME (a64_step (a64_step_all st insns) (A64Ret rn))
Proof
  Induct
  >- (rpt strip_tac >>
      REWRITE_TAC[a64_step_all_def, LENGTH] >>
      irule a64_run_step_ret >>
      qspecl_then [‘base’, ‘k’] mp_tac n2w_4k_off >> fs[])
  >- (rpt strip_tac >>
      REWRITE_TAC[a64_step_all_def, LENGTH] >>
      ‘a64_run_words_from (SUC (SUC (LENGTH insns))) base code st =
         a64_run_words_from (SUC (LENGTH insns)) base code (a64_step st h)’ by
        (‘k < 1024’ by (qpat_x_assum ‘_ < 1024’ mp_tac >> simp[LENGTH] >> decide_tac) >>
         qspecl_then [‘base’, ‘k’] mp_tac n2w_4k_off >>
         impl_tac >- simp[] >> strip_tac >>
         qpat_x_assum ‘∀i. i < LENGTH _ ⇒ _’ (qspec_then ‘0n’ mp_tac) >>
         simp[] >> strip_tac >>
         qspecl_then [‘SUC (LENGTH insns)’, ‘base’, ‘code’, ‘st’, ‘h’]
           mp_tac a64_run_step_nonret >>
         gvs[]) >>
      pop_assum (fn th => REWRITE_TAC[th]) >>
      qpat_x_assum ‘∀k base code st rn. _’
        (mp_tac o Q.SPECL [‘k + 1’, ‘base’, ‘code’, ‘a64_step st h’, ‘rn’]) >>
      impl_tac
      >- (rpt conj_tac
          >- (qpat_x_assum ‘_ < 1024’ mp_tac >> simp[LENGTH] >> decide_tac)
          >- (qpat_x_assum ‘∀i. i < LENGTH _ ⇒ _’ (qspec_then ‘0n’ mp_tac) >>
              simp[] >> strip_tac >>
              ‘4 * (k + 1) = 4 * k + 4’ by decide_tac >>
              pop_assum (fn th => REWRITE_TAC[th]) >>
              ONCE_REWRITE_TAC[GSYM word_add_n2w] >>
              REWRITE_TAC[WORD_ADD_ASSOC] >> simp[])
          >- (rpt strip_tac >>
              qpat_x_assum ‘∀i. i < LENGTH _ ⇒ _’ (qspec_then ‘SUC i’ mp_tac) >>
              ‘k + 1 + i = k + SUC i’ by decide_tac >>
              simp[])
          >- (qpat_x_assum ‘k + LENGTH _ < LENGTH code’ mp_tac >> simp[LENGTH] >> decide_tac)
          >- (qpat_x_assum ‘a64_decode _ = SOME (A64Ret rn)’ mp_tac >>
              ‘k + 1 + LENGTH insns = k + SUC (LENGTH insns)’ by decide_tac >>
              simp[])) >>
      simp[])
QED

(* --- One-line non-branching step simplification lemmas --- *)

Theorem step_movz64:
  ∀s rd imm16. rd ≠ 31w ⇒
    a64_step s (A64Movz T rd imm16 0w) =
      s with <| regs := (rd =+ w2w imm16) s.regs; pc := s.pc + 4w |>
Proof
  simp[a64_step_def, a64_write_sized_def, a64_write_reg_def]
QED

Theorem step_add64:
  ∀s rd rn rm. rd ≠ 31w ⇒
    a64_step s (A64AluReg T A64Add rd rn rm) =
      s with <| regs := (rd =+ a64_read_reg s rn + a64_read_reg s rm) s.regs;
                pc := s.pc + 4w |>
Proof
  simp[a64_step_def, a64_write_sized_def, a64_write_reg_def]
QED

Theorem step_mul64:
  ∀s rd rn rm. rd ≠ 31w ⇒
    a64_step s (A64AluReg T A64Mul rd rn rm) =
      s with <| regs := (rd =+ a64_read_reg s rn * a64_read_reg s rm) s.regs;
                pc := s.pc + 4w |>
Proof
  simp[a64_step_def, a64_write_sized_def, a64_write_reg_def]
QED

Theorem step_asrv64:
  ∀s rd rn rm. rd ≠ 31w ⇒
    a64_step s (A64AluReg T A64Asrv rd rn rm) =
      s with <| regs := (rd =+ a64_read_reg s rn >> (w2n (a64_read_reg s rm) MOD 64)) s.regs;
                pc := s.pc + 4w |>
Proof
  simp[a64_step_def, a64_write_sized_def, a64_write_reg_def]
QED

Theorem step_lslv64:
  ∀s rd rn rm. rd ≠ 31w ⇒
    a64_step s (A64AluReg T A64Lslv rd rn rm) =
      s with <| regs := (rd =+ a64_read_reg s rn << (w2n (a64_read_reg s rm) MOD 64)) s.regs;
                pc := s.pc + 4w |>
Proof
  simp[a64_step_def, a64_write_sized_def, a64_write_reg_def]
QED

Theorem step_lsrv64:
  ∀s rd rn rm. rd ≠ 31w ⇒
    a64_step s (A64AluReg T A64Lsrv rd rn rm) =
      s with <| regs := (rd =+ a64_read_reg s rn >>> (w2n (a64_read_reg s rm) MOD 64)) s.regs;
                pc := s.pc + 4w |>
Proof
  simp[a64_step_def, a64_write_sized_def, a64_write_reg_def]
QED

Theorem step_orr64_mov:
  ∀s rd rm. rd ≠ 31w ⇒
    a64_step s (A64AluReg T A64Orr rd 31w rm) =
      s with <| regs := (rd =+ a64_read_reg s rm) s.regs; pc := s.pc + 4w |>
Proof
  simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_reg_def]
QED

Theorem step_ldr64_0:
  ∀s rt rn. rt ≠ 31w ∧ rn ≠ 31w ⇒
    a64_step s (A64LdrUoff T rt rn 0w) =
      s with <| regs := (rt =+ read_u64 s.mem (s.regs rn)) s.regs;
                pc := s.pc + 4w |>
Proof
  simp[a64_step_def, a64_write_sized_def, a64_write_reg_def, a64_read_base_def,
       read_u64_def]
QED

Theorem step_ret30:
  ∀s. a64_step s (A64Ret 30w) = s with pc := s.regs 30w
Proof
  simp[a64_step_def, a64_read_reg_def]
QED

val fast_step_rws =
  [a64_step_all_def, step_movz64, step_add64, step_mul64, step_asrv64,
   step_lslv64, step_lsrv64, step_orr64_mov, step_ldr64_0, step_ret30,
   a64_read_reg_def, APPLY_UPDATE_THM];

(* --- O(1)-term-size concrete block execution lemmas --- *)

Theorem factor_fold_exec:
  ∀s x:word64. s.regs 0w = vfix x ∧ fix_fits x ⇒
    let s' = a64_step (a64_step_all s [
      A64Movz T 1w (w2w (vfix 5w)) 0w;
      A64Movz T 16w 2w 0w;
      A64AluReg T A64Asrv 17w 1w 16w;
      A64AluReg T A64Asrv 18w 0w 16w;
      A64AluReg T A64Mul 2w 17w 18w;
      A64AluReg T A64Lslv 2w 2w 16w;
      A64AluReg T A64Orr 0w 31w 2w]) (A64Ret 30w) in
    s'.pc = s.regs 30w ∧ s'.mem = s.mem ∧ s'.regs 0w = vfix (5w * x)
Proof
  rpt strip_tac >>
  ‘fix_fits (5w:word64)’ by (simp[fix_fits_def] >> EVAL_TAC) >>
  ‘(w2w (w2w (vfix 5w) : word16) : word64) = vfix 5w’ by (simp[vfix_def] >> EVAL_TAC) >>
  qabbrev_tac ‘s1 = a64_step s  (A64Movz T 1w (w2w (vfix 5w)) 0w)’ >>
  ‘s1.regs 0w = vfix x ∧ s1.regs 1w = vfix 5w ∧ s1.regs 30w = s.regs 30w ∧ s1.mem = s.mem’ by
    simp[Abbr ‘s1’, step_movz64, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s2 = a64_step s1 (A64Movz T 16w 2w 0w)’ >>
  ‘s2.regs 0w = vfix x ∧ s2.regs 1w = vfix 5w ∧ s2.regs 16w = 2w ∧ s2.regs 30w = s.regs 30w ∧ s2.mem = s.mem’ by
    simp[Abbr ‘s2’, step_movz64, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s3 = a64_step s2 (A64AluReg T A64Asrv 17w 1w 16w)’ >>
  ‘s3.regs 0w = vfix x ∧ s3.regs 16w = 2w ∧ s3.regs 17w = 5w ∧ s3.regs 30w = s.regs 30w ∧ s3.mem = s.mem’ by
    simp[Abbr ‘s3’, step_asrv64, a64_read_reg_def, APPLY_UPDATE_THM, GSYM vfixval_def, fix_fits_fixval_fix] >>
  qabbrev_tac ‘s4 = a64_step s3 (A64AluReg T A64Asrv 18w 0w 16w)’ >>
  ‘s4.regs 16w = 2w ∧ s4.regs 17w = 5w ∧ s4.regs 18w = x ∧ s4.regs 30w = s.regs 30w ∧ s4.mem = s.mem’ by
    simp[Abbr ‘s4’, step_asrv64, a64_read_reg_def, APPLY_UPDATE_THM, GSYM vfixval_def, fix_fits_fixval_fix] >>
  qabbrev_tac ‘s5 = a64_step s4 (A64AluReg T A64Mul 2w 17w 18w)’ >>
  ‘s5.regs 16w = 2w ∧ s5.regs 2w = 5w * x ∧ s5.regs 30w = s.regs 30w ∧ s5.mem = s.mem’ by
    simp[Abbr ‘s5’, step_mul64, a64_read_reg_def, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s6 = a64_step s5 (A64AluReg T A64Lslv 2w 2w 16w)’ >>
  ‘s6.regs 2w = vfix (5w * x) ∧ s6.regs 30w = s.regs 30w ∧ s6.mem = s.mem’ by
    simp[Abbr ‘s6’, step_lslv64, a64_read_reg_def, APPLY_UPDATE_THM, GSYM vfix_def] >>
  qabbrev_tac ‘s7 = a64_step s6 (A64AluReg T A64Orr 0w 31w 2w)’ >>
  ‘s7.regs 0w = vfix (5w * x) ∧ s7.regs 30w = s.regs 30w ∧ s7.mem = s.mem’ by
    simp[Abbr ‘s7’, step_orr64_mov, a64_read_reg_def, APPLY_UPDATE_THM] >>
  simp[LET_THM, a64_step_all_def] >>
  qpat_x_assum ‘Abbrev (s1 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s2 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s3 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s4 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s5 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s6 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s7 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[step_ret30]
QED

Theorem factor_expr_exec:
  ∀s a b c:word64.
    s.regs 0w = vfix a ∧ s.regs 1w = vfix b ∧ s.regs 2w = vfix c ∧
    fix_fits a ∧ fix_fits (b + c) ⇒
    let s' = a64_step (a64_step_all s [
      A64AluReg T A64Add 3w 1w 2w;
      A64Movz T 16w 2w 0w;
      A64AluReg T A64Asrv 17w 0w 16w;
      A64AluReg T A64Asrv 18w 3w 16w;
      A64AluReg T A64Mul 4w 17w 18w;
      A64AluReg T A64Lslv 4w 4w 16w;
      A64AluReg T A64Orr 0w 31w 4w]) (A64Ret 30w) in
    s'.pc = s.regs 30w ∧ s'.mem = s.mem ∧ s'.regs 0w = vfix (a * (b + c))
Proof
  rpt strip_tac >>
  qabbrev_tac ‘s1 = a64_step s  (A64AluReg T A64Add 3w 1w 2w)’ >>
  ‘s1.regs 0w = vfix a ∧ s1.regs 3w = vfix (b + c) ∧ s1.regs 30w = s.regs 30w ∧ s1.mem = s.mem’ by
    simp[Abbr ‘s1’, step_add64, a64_read_reg_def, APPLY_UPDATE_THM, vfix_add] >>
  qabbrev_tac ‘s2 = a64_step s1 (A64Movz T 16w 2w 0w)’ >>
  ‘s2.regs 0w = vfix a ∧ s2.regs 3w = vfix (b + c) ∧ s2.regs 16w = 2w ∧ s2.regs 30w = s.regs 30w ∧ s2.mem = s.mem’ by
    simp[Abbr ‘s2’, step_movz64, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s3 = a64_step s2 (A64AluReg T A64Asrv 17w 0w 16w)’ >>
  ‘s3.regs 3w = vfix (b + c) ∧ s3.regs 16w = 2w ∧ s3.regs 17w = a ∧ s3.regs 30w = s.regs 30w ∧ s3.mem = s.mem’ by
    simp[Abbr ‘s3’, step_asrv64, a64_read_reg_def, APPLY_UPDATE_THM, GSYM vfixval_def, fix_fits_fixval_fix] >>
  qabbrev_tac ‘s4 = a64_step s3 (A64AluReg T A64Asrv 18w 3w 16w)’ >>
  ‘s4.regs 16w = 2w ∧ s4.regs 17w = a ∧ s4.regs 18w = b + c ∧ s4.regs 30w = s.regs 30w ∧ s4.mem = s.mem’ by
    simp[Abbr ‘s4’, step_asrv64, a64_read_reg_def, APPLY_UPDATE_THM, GSYM vfixval_def, fix_fits_fixval_fix] >>
  qabbrev_tac ‘s5 = a64_step s4 (A64AluReg T A64Mul 4w 17w 18w)’ >>
  ‘s5.regs 16w = 2w ∧ s5.regs 4w = a * (b + c) ∧ s5.regs 30w = s.regs 30w ∧ s5.mem = s.mem’ by
    simp[Abbr ‘s5’, step_mul64, a64_read_reg_def, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s6 = a64_step s5 (A64AluReg T A64Lslv 4w 4w 16w)’ >>
  ‘s6.regs 4w = vfix (a * (b + c)) ∧ s6.regs 30w = s.regs 30w ∧ s6.mem = s.mem’ by
    simp[Abbr ‘s6’, step_lslv64, a64_read_reg_def, APPLY_UPDATE_THM, GSYM vfix_def] >>
  qabbrev_tac ‘s7 = a64_step s6 (A64AluReg T A64Orr 0w 31w 4w)’ >>
  ‘s7.regs 0w = vfix (a * (b + c)) ∧ s7.regs 30w = s.regs 30w ∧ s7.mem = s.mem’ by
    simp[Abbr ‘s7’, step_orr64_mov, a64_read_reg_def, APPLY_UPDATE_THM] >>
  simp[LET_THM, a64_step_all_def] >>
  qpat_x_assum ‘Abbrev (s1 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s2 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s3 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s4 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s5 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s6 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s7 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[step_ret30]
QED

Theorem handle_frame_exec:
  ∀s.
    let s' = a64_step (a64_step_all s [
      A64Movz T 16w 3w 0w;
      A64AluReg T A64Lsrv 17w 0w 16w;
      A64AluReg T A64Lslv 17w 17w 16w;
      A64LdrUoff T 1w 17w 0w;
      A64AluReg T A64Orr 0w 31w 1w]) (A64Ret 30w) in
    s'.pc = s.regs 30w ∧ s'.mem = s.mem ∧ s'.regs 0w = read_u64 s.mem (vptr (s.regs 0w))
Proof
  rpt strip_tac >>
  qabbrev_tac ‘s1 = a64_step s  (A64Movz T 16w 3w 0w)’ >>
  ‘s1.regs 0w = s.regs 0w ∧ s1.regs 16w = 3w ∧ s1.regs 30w = s.regs 30w ∧ s1.mem = s.mem’ by
    simp[Abbr ‘s1’, step_movz64, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s2 = a64_step s1 (A64AluReg T A64Lsrv 17w 0w 16w)’ >>
  ‘s2.regs 16w = 3w ∧ s2.regs 17w = s.regs 0w >>> 3 ∧ s2.regs 30w = s.regs 30w ∧ s2.mem = s.mem’ by
    simp[Abbr ‘s2’, step_lsrv64, a64_read_reg_def, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s3 = a64_step s2 (A64AluReg T A64Lslv 17w 17w 16w)’ >>
  ‘s3.regs 17w = vptr (s.regs 0w) ∧ s3.regs 30w = s.regs 30w ∧ s3.mem = s.mem’ by
    simp[Abbr ‘s3’, step_lslv64, a64_read_reg_def, APPLY_UPDATE_THM, GSYM vptr_def] >>
  qabbrev_tac ‘s4 = a64_step s3 (A64LdrUoff T 1w 17w 0w)’ >>
  ‘s4.regs 1w = read_u64 s.mem (vptr (s.regs 0w)) ∧ s4.regs 30w = s.regs 30w ∧ s4.mem = s.mem’ by
    simp[Abbr ‘s4’, step_ldr64_0, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s5 = a64_step s4 (A64AluReg T A64Orr 0w 31w 1w)’ >>
  ‘s5.regs 0w = read_u64 s.mem (vptr (s.regs 0w)) ∧ s5.regs 30w = s.regs 30w ∧ s5.mem = s.mem’ by
    simp[Abbr ‘s5’, step_orr64_mov, a64_read_reg_def, APPLY_UPDATE_THM] >>
  simp[LET_THM, a64_step_all_def] >>
  qpat_x_assum ‘Abbrev (s1 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s2 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s3 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s4 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (s5 = _)’ (fn th => REWRITE_TAC[SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[step_ret30]
QED

(* --- End-to-end ARM64 machine-code refinement theorems --- *)

Theorem factor_fold_arm64_refines:
  ∀bc s env x.
    bc.pc = 0 ∧
    bc.regs 0 = vfix x ∧
    env 0 = VNum (NInt (w2i x)) ∧
    fix_fits x ∧
    fix_fits (5w * x) ∧
    w2i (5w * x) = 5 * w2i x ∧
    arm64_state_rel bc s ⇒
    ∃s' w h'.
      a64_run_words 8 factor_fold_arm64_words s = SOME s' ∧
      bc_eval 3 factor_fold_prog bc = SOME (w, h') ∧
      s'.pc = s.regs 30w ∧
      s'.mem = s.mem ∧
      s'.regs 0w = vfix (5w * x) ∧
      s'.regs 0w = w ∧
      kl_eval env (KEMul (KELit (VNum (NInt 5))) (KEVar 0)) = SOME (VNum (NInt (5 * w2i x))) ∧
      val_rel h' (s'.regs 0w) (VNum (NInt (5 * w2i x)))
Proof
  rpt strip_tac >>
  ‘fix_fits (5w:word64)’ by (simp[fix_fits_def] >> EVAL_TAC) >>
  ‘w2i (5w:word64) = 5’ by EVAL_TAC >>
  ‘s.regs 0w = vfix x’ by (fs[arm64_state_rel_def] >> first_x_assum (qspec_then ‘0’ mp_tac) >> simp[]) >>
  ‘bc_eval 3 factor_fold_prog bc = SOME (vfix (5w * x), bc.heap)’ by
    (PURE_REWRITE_TAC[numLib.num_CONV “3n”, numLib.num_CONV “2n”, numLib.num_CONV “1n”, bc_eval_def] >>
     simp[bc_step_def, factor_fold_prog_def, APPLY_UPDATE_THM,
          fix_is_fix, fix_fits_fixval_fix]) >>
  qabbrev_tac ‘insns = [
    A64Movz T 1w (w2w (vfix 5w)) 0w;
    A64Movz T 16w 2w 0w;
    A64AluReg T A64Asrv 17w 1w 16w;
    A64AluReg T A64Asrv 18w 0w 16w;
    A64AluReg T A64Mul 2w 17w 18w;
    A64AluReg T A64Lslv 2w 2w 16w;
    A64AluReg T A64Orr 0w 31w 2w]’ >>
  ‘a64_run_words 8 factor_fold_arm64_words s =
     SOME (a64_step (a64_step_all s insns) (A64Ret 30w))’ by
    (simp[a64_run_words_def] >>
     ‘8n = SUC (LENGTH insns)’ by simp[Abbr ‘insns’] >>
     pop_assum (fn th => SUBST1_TAC th) >>
     irule a64_run_words_from_trace >> qexists_tac ‘0n’ >>
     simp[Abbr ‘insns’, factor_fold_arm64_words_def, a64_emit_lit_fix_u16_def,
          a64_emit_mul_fix_def, a64_emit_ret_def, a64_enc_mov64_def] >>
     rpt conj_tac
     >- (rpt strip_tac >>
         ‘i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6’ by decide_tac >>
         gvs[decode_a64_enc_movz64, decode_a64_enc_asrv64, decode_a64_enc_mul64,
             decode_a64_enc_lslv64, decode_a64_enc_orr64] >>
         simp[a64_step_def])
     >- simp[decode_a64_enc_ret30]) >>
  mp_tac (Q.SPECL [‘s’, ‘x’] factor_fold_exec) >>
  simp[LET_THM, Abbr ‘insns’, kl_eval_def] >> strip_tac >>
  ‘val_rel bc.heap (vfix (5w * x)) (VNum (NInt (w2i (5w * x))))’ by
    (irule val_rel_fixnum >> simp[]) >>
  gvs[]
QED

Theorem factor_expr_arm64_refines:
  ∀bc s env a b c.
    bc.pc = 0 ∧
    bc.regs 0 = vfix a ∧ bc.regs 1 = vfix b ∧ bc.regs 2 = vfix c ∧
    env 0 = VNum (NInt (w2i a)) ∧
    env 1 = VNum (NInt (w2i b)) ∧
    env 2 = VNum (NInt (w2i c)) ∧
    fix_fits a ∧ fix_fits b ∧ fix_fits c ∧ fix_fits (b + c) ∧
    fix_fits (a * (b + c)) ∧
    w2i (a * (b + c)) = w2i a * (w2i b + w2i c) ∧
    arm64_state_rel bc s ⇒
    ∃s' w h'.
      a64_run_words 8 factor_expr_arm64_words s = SOME s' ∧
      bc_eval 3 factor_expr_prog bc = SOME (w, h') ∧
      s'.pc = s.regs 30w ∧
      s'.mem = s.mem ∧
      s'.regs 0w = vfix (a * (b + c)) ∧
      s'.regs 0w = w ∧
      kl_eval env (KEMul (KEVar 0) (KEAdd (KEVar 1) (KEVar 2))) =
        SOME (VNum (NInt (w2i a * (w2i b + w2i c)))) ∧
      val_rel h' (s'.regs 0w) (VNum (NInt (w2i a * (w2i b + w2i c))))
Proof
  rpt strip_tac >>
  ‘w2i (b + c) = w2i b + w2i c’ by (irule fix_fits_add_w2i >> simp[]) >>
  ‘s.regs 0w = vfix a’ by (fs[arm64_state_rel_def] >> first_x_assum (qspec_then ‘0’ mp_tac) >> simp[]) >>
  ‘s.regs 1w = vfix b’ by (fs[arm64_state_rel_def] >> first_x_assum (qspec_then ‘1’ mp_tac) >> simp[]) >>
  ‘s.regs 2w = vfix c’ by (fs[arm64_state_rel_def] >> first_x_assum (qspec_then ‘2’ mp_tac) >> simp[]) >>
  ‘bc_eval 3 factor_expr_prog bc = SOME (vfix (a * (b + c)), bc.heap)’ by
    (PURE_REWRITE_TAC[numLib.num_CONV “3n”, numLib.num_CONV “2n”, numLib.num_CONV “1n”, bc_eval_def] >>
     simp[bc_step_def, factor_expr_prog_def, APPLY_UPDATE_THM,
          fix_is_fix, fix_fits_fixval_fix]) >>
  qabbrev_tac ‘insns = [
    A64AluReg T A64Add 3w 1w 2w;
    A64Movz T 16w 2w 0w;
    A64AluReg T A64Asrv 17w 0w 16w;
    A64AluReg T A64Asrv 18w 3w 16w;
    A64AluReg T A64Mul 4w 17w 18w;
    A64AluReg T A64Lslv 4w 4w 16w;
    A64AluReg T A64Orr 0w 31w 4w]’ >>
  ‘a64_run_words 8 factor_expr_arm64_words s =
     SOME (a64_step (a64_step_all s insns) (A64Ret 30w))’ by
    (simp[a64_run_words_def] >>
     ‘8n = SUC (LENGTH insns)’ by simp[Abbr ‘insns’] >>
     pop_assum (fn th => SUBST1_TAC th) >>
     irule a64_run_words_from_trace >> qexists_tac ‘0n’ >>
     simp[Abbr ‘insns’, factor_expr_arm64_words_def, a64_emit_add_fix_def,
          a64_emit_mul_fix_def, a64_emit_ret_def, a64_enc_mov64_def] >>
     rpt conj_tac
     >- (rpt strip_tac >>
         ‘i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6’ by decide_tac >>
         gvs[decode_a64_enc_add64, decode_a64_enc_movz64, decode_a64_enc_asrv64,
             decode_a64_enc_mul64, decode_a64_enc_lslv64, decode_a64_enc_orr64] >>
         simp[a64_step_def])
     >- simp[decode_a64_enc_ret30]) >>
  mp_tac (Q.SPECL [‘s’, ‘a’, ‘b’, ‘c’] factor_expr_exec) >>
  simp[LET_THM, Abbr ‘insns’, kl_eval_def] >> strip_tac >>
  ‘val_rel bc.heap (vfix (a * (b + c))) (VNum (NInt (w2i (a * (b + c)))))’ by
    (irule val_rel_fixnum >> simp[]) >>
  gvs[]
QED

Theorem handle_frame_arm64_refines:
  ∀bc s env va vd.
    bc.pc = 0 ∧
    env 0 = VCons va vd ∧
    vtag (bc.regs 0) = TAG_PAIR ∧
    bc.heap.mem (vptr (bc.regs 0)) ≠ VM_FORWARD ∧
    val_rel bc.heap (bc.regs 0) (VCons va vd) ∧
    arm64_state_rel bc s ⇒
    ∃s' w h'.
      a64_run_words 6 handle_frame_arm64_words s = SOME s' ∧
      bc_eval 2 handle_frame_prog bc = SOME (w, h') ∧
      s'.pc = s.regs 30w ∧
      s'.mem = s.mem ∧
      s'.regs 0w = bc.heap.mem (vptr (bc.regs 0)) ∧
      s'.regs 0w = w ∧
      kl_eval env (KEHd (KEVar 0)) = SOME va ∧
      val_rel h' (s'.regs 0w) va
Proof
  rpt strip_tac >>
  ‘s.regs 0w = bc.regs 0’ by
    (fs[arm64_state_rel_def] >> first_x_assum (qspec_then ‘0’ mp_tac) >> simp[]) >>
  ‘aligned8 (vptr (bc.regs 0))’ by simp[aligned8_def, ptr_aligned] >>
  ‘read_u64 s.mem (vptr (bc.regs 0)) = bc.heap.mem (vptr (bc.regs 0))’ by
    fs[arm64_state_rel_def] >>
  ‘bc_eval 2 handle_frame_prog bc = SOME (bc.heap.mem (vptr (bc.regs 0)), bc.heap)’ by
    (PURE_REWRITE_TAC[numLib.num_CONV “2n”, numLib.num_CONV “1n”, bc_eval_def] >>
     simp[bc_step_def, handle_frame_prog_def, APPLY_UPDATE_THM]) >>
  ‘val_rel bc.heap (bc.heap.mem (vptr (bc.regs 0))) va’ by
    (mp_tac (SPECL [“handle_frame_prog”, “bc:bc_state”, “1n”, “0n”, “va:kl_val”, “vd:kl_val”] bc_hd_refines) >>
     simp[handle_frame_prog_def, bc_step_def, APPLY_UPDATE_THM]) >>
  qabbrev_tac ‘insns = [
    A64Movz T 16w 3w 0w;
    A64AluReg T A64Lsrv 17w 0w 16w;
    A64AluReg T A64Lslv 17w 17w 16w;
    A64LdrUoff T 1w 17w 0w;
    A64AluReg T A64Orr 0w 31w 1w]’ >>
  ‘a64_run_words 6 handle_frame_arm64_words s =
     SOME (a64_step (a64_step_all s insns) (A64Ret 30w))’ by
    (simp[a64_run_words_def] >>
     ‘6n = SUC (LENGTH insns)’ by simp[Abbr ‘insns’] >>
     pop_assum (fn th => SUBST1_TAC th) >>
     irule a64_run_words_from_trace >> qexists_tac ‘0n’ >>
     simp[Abbr ‘insns’, handle_frame_arm64_words_def, a64_emit_hd_def,
          a64_emit_ret_def, a64_enc_mov64_def] >>
     rpt conj_tac
     >- (rpt strip_tac >>
         ‘i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4’ by decide_tac >>
         gvs[decode_a64_enc_movz64, decode_a64_enc_lsrv64, decode_a64_enc_lslv64,
             decode_a64_enc_ldr64, decode_a64_enc_orr64] >>
         simp[a64_step_def])
     >- simp[decode_a64_enc_ret30]) >>
  mp_tac (Q.SPEC ‘s’ handle_frame_exec) >>
  simp[LET_THM, Abbr ‘insns’, kl_eval_def]
QED

val _ = export_theory ();
