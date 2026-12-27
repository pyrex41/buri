(* Register bytecode semantics and val_rel-preserving refinement theorems for
   Shen/JIT v0.23's scalar/pair bytecode core. *)
open HolKernel Parse boolLib bossLib;
open wordsTheory integerTheory integer_wordTheory blastLib optionTheory listTheory
     arithmeticTheory buriShen0ValueTheory buriShen0MemTheory buriShen0HeapTheory;

val _ = new_theory "buriShen0Bytecode";

(* Register bytecode instruction set (shen-jit v0.23 core subset). *)
Datatype:
  bc_instr =
    BcMov num num
  | BcLitFix num word64
  | BcAddFix num num num
  | BcSubFix num num num
  | BcMulFix num num num
  | BcCons num num num
  | BcHd num num
  | BcTl num num
  | BcEq num num num
  | BcJz num num
  | BcJmp num
  | BcRet num
End

(* Register machine state over the Shen/0 semispace heap. *)
Datatype:
  bc_state = <|
    pc : num;
    regs : num -> word64;
    heap : s0_heap
  |>
End

(* Single-step transition: INL s' continues, INR w returns, NONE traps. *)
Definition bc_step_def:
  bc_step (code:bc_instr list) (s:bc_state) =
    if s.pc ≥ LENGTH code then NONE
    else
      case EL s.pc code of
        BcMov rd rs =>
          SOME (INL (s with <| pc := s.pc + 1; regs := (rd =+ s.regs rs) s.regs |>))
      | BcLitFix rd n =>
          if fix_fits n then
            SOME (INL (s with <| pc := s.pc + 1; regs := (rd =+ vfix n) s.regs |>))
          else NONE
      | BcAddFix rd r1 r2 =>
          let w1 = s.regs r1 in
          let w2 = s.regs r2 in
          if vis_fix w1 ∧ vis_fix w2 then
            let r = vfixval w1 + vfixval w2 in
            if fix_fits r then
              SOME (INL (s with <| pc := s.pc + 1; regs := (rd =+ vfix r) s.regs |>))
            else NONE
          else NONE
      | BcSubFix rd r1 r2 =>
          let w1 = s.regs r1 in
          let w2 = s.regs r2 in
          if vis_fix w1 ∧ vis_fix w2 then
            let r = vfixval w1 - vfixval w2 in
            if fix_fits r then
              SOME (INL (s with <| pc := s.pc + 1; regs := (rd =+ vfix r) s.regs |>))
            else NONE
          else NONE
      | BcMulFix rd r1 r2 =>
          let w1 = s.regs r1 in
          let w2 = s.regs r2 in
          if vis_fix w1 ∧ vis_fix w2 then
            let r = vfixval w1 * vfixval w2 in
            if fix_fits r ∧ w2i r = w2i (vfixval w1) * w2i (vfixval w2) then
              SOME (INL (s with <| pc := s.pc + 1; regs := (rd =+ vfix r) s.regs |>))
            else NONE
          else NONE
      | BcCons rd r1 r2 =>
          (case s0_alloc_pair s.heap (s.regs r1) (s.regs r2) of
             NONE => NONE
           | SOME (h', w) =>
               SOME (INL (s with <| pc := s.pc + 1; regs := (rd =+ w) s.regs; heap := h' |>)))
      | BcHd rd rs =>
          let w = s.regs rs in
          if vtag w = TAG_PAIR ∧ s.heap.mem (vptr w) ≠ VM_FORWARD then
            SOME (INL (s with <| pc := s.pc + 1; regs := (rd =+ s.heap.mem (vptr w)) s.regs |>))
          else NONE
      | BcTl rd rs =>
          let w = s.regs rs in
          if vtag w = TAG_PAIR ∧ s.heap.mem (vptr w) ≠ VM_FORWARD then
            SOME (INL (s with <| pc := s.pc + 1; regs := (rd =+ s.heap.mem (vptr w + 8w)) s.regs |>))
          else NONE
      | BcEq rd r1 r2 =>
          let b = (if s.regs r1 = s.regs r2 then VM_TRUE else VM_FALSE) in
          SOME (INL (s with <| pc := s.pc + 1; regs := (rd =+ b) s.regs |>))
      | BcJz rs target =>
          SOME (INL (s with pc := (if s.regs rs = VM_FALSE then target else s.pc + 1)))
      | BcJmp target =>
          SOME (INL (s with pc := target))
      | BcRet rs =>
          SOME (INR (s.regs rs))
End

(* Fuel-clocked bytecode evaluator returning (result_word, final_heap). *)
Definition bc_eval_def:
  bc_eval 0 code s = NONE ∧
  bc_eval (SUC f) code s =
    case bc_step code s of
      NONE => NONE
    | SOME (INR w) => SOME (w, s.heap)
    | SOME (INL s') => bc_eval f code s'
End

Theorem bc_eval_mono:
  ∀f1 f2 code s res.
    bc_eval f1 code s = SOME res ∧ f1 ≤ f2 ⇒ bc_eval f2 code s = SOME res
Proof
  Induct_on ‘f1’ >> rpt strip_tac >> gvs[bc_eval_def] >>
  Cases_on ‘f2’ >> gvs[bc_eval_def, AllCaseEqs()] >>
  res_tac >> gvs[]
QED

(* --- Per-instruction val_rel refinement theorems --- *)

Theorem bc_mov_refines:
  ∀code s rd rs v.
    s.pc < LENGTH code ∧ EL s.pc code = BcMov rd rs ∧
    val_rel s.heap (s.regs rs) v ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧ s'.heap = s.heap ∧
      val_rel s'.heap (s'.regs rd) v
Proof
  rw[bc_step_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem bc_lit_fix_refines:
  ∀code s rd n.
    s.pc < LENGTH code ∧ EL s.pc code = BcLitFix rd n ∧
    fix_fits n ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧ s'.heap = s.heap ∧
      s'.regs rd = vfix n ∧
      val_rel s'.heap (s'.regs rd) (VNum (NInt (w2i n)))
Proof
  rw[bc_step_def, combinTheory.APPLY_UPDATE_THM, val_rel_fixnum]
QED

Theorem bc_add_fix_refines:
  ∀code s rd r1 r2 a b.
    s.pc < LENGTH code ∧ EL s.pc code = BcAddFix rd r1 r2 ∧
    s.regs r1 = vfix a ∧ s.regs r2 = vfix b ∧
    fix_fits a ∧ fix_fits b ∧ fix_fits (a + b) ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧ s'.heap = s.heap ∧
      s'.regs rd = vfix (a + b) ∧
      val_rel s'.heap (s'.regs rd) (VNum (NInt (w2i a + w2i b)))
Proof
  rw[bc_step_def, fix_is_fix, fix_fits_fixval_fix, combinTheory.APPLY_UPDATE_THM] >>
  imp_res_tac fix_fits_add_w2i >>
  metis_tac[val_rel_fixnum]
QED

Theorem bc_sub_fix_refines:
  ∀code s rd r1 r2 a b.
    s.pc < LENGTH code ∧ EL s.pc code = BcSubFix rd r1 r2 ∧
    s.regs r1 = vfix a ∧ s.regs r2 = vfix b ∧
    fix_fits a ∧ fix_fits b ∧ fix_fits (a - b) ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧ s'.heap = s.heap ∧
      s'.regs rd = vfix (a - b) ∧
      val_rel s'.heap (s'.regs rd) (VNum (NInt (w2i a - w2i b)))
Proof
  rw[bc_step_def, fix_is_fix, fix_fits_fixval_fix, combinTheory.APPLY_UPDATE_THM] >>
  ‘w2i (a - b) = w2i a - w2i b’ by (irule fix_fits_sub_w2i >> simp[]) >>
  ‘val_rel s.heap (vfix (a - b)) (VNum (NInt (w2i (a - b))))’ by
    (irule val_rel_fixnum >> simp[]) >>
  gvs[]
QED

Theorem bc_mul_fix_refines:
  ∀code s rd r1 r2 a b.
    s.pc < LENGTH code ∧ EL s.pc code = BcMulFix rd r1 r2 ∧
    s.regs r1 = vfix a ∧ s.regs r2 = vfix b ∧
    fix_fits a ∧ fix_fits b ∧ fix_fits (a * b) ∧
    w2i (a * b) = w2i a * w2i b ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧ s'.heap = s.heap ∧
      s'.regs rd = vfix (a * b) ∧
      val_rel s'.heap (s'.regs rd) (VNum (NInt (w2i a * w2i b)))
Proof
  rw[bc_step_def, fix_is_fix, fix_fits_fixval_fix, combinTheory.APPLY_UPDATE_THM] >>
  ‘val_rel s.heap (vfix (a * b)) (VNum (NInt (w2i (a * b))))’ by
    (irule val_rel_fixnum >> simp[]) >>
  gvs[]
QED

Theorem bc_mul_fix_refines_int:
  ∀code s rd r1 r2 a b.
    s.pc < LENGTH code ∧ EL s.pc code = BcMulFix rd r1 r2 ∧
    s.regs r1 = vfix a ∧ s.regs r2 = vfix b ∧
    fix_fits a ∧ fix_fits b ∧
    -2305843009213693952 ≤ w2i a * w2i b ∧ w2i a * w2i b < 2305843009213693952 ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧ s'.heap = s.heap ∧
      s'.regs rd = vfix (a * b) ∧
      val_rel s'.heap (s'.regs rd) (VNum (NInt (w2i a * w2i b)))
Proof
  rpt strip_tac >>
  imp_res_tac fix_fits_mul_w2i >>
  irule bc_mul_fix_refines >> simp[]
QED

Theorem bc_cons_refines:
  ∀code s rd r1 r2 va vd.
    s.pc < LENGTH code ∧ EL s.pc code = BcCons rd r1 r2 ∧
    spaces_disjoint s.heap ∧
    aligned8 s.heap.hp ∧ s.heap.from_base <=+ s.heap.hp ∧
    s.heap.hp + 16w <=+ s.heap.limit ∧ s.heap.limit <=+ s.heap.from_end ∧
    pair_no_wrap s.heap.hp ∧
    val_rel s.heap (s.regs r1) va ∧ val_rel s.heap (s.regs r2) vd ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧
      s'.regs rd = s.heap.hp || TAG_PAIR ∧
      s'.heap.hp = s.heap.hp + 16w ∧
      s'.heap.mem s.heap.hp = s.regs r1 ∧
      s'.heap.mem (s.heap.hp + 8w) = s.regs r2 ∧
      (∀w v. val_rel s.heap w v ⇒ val_rel s'.heap w v) ∧
      val_rel s'.heap (s'.regs rd) (VCons va vd)
Proof
  rpt strip_tac >>
  ‘∃h' wnew. s0_alloc_pair s.heap (s.regs r1) (s.regs r2) = SOME (h', wnew)’ by
    simp[s0_alloc_pair_def] >>
  imp_res_tac alloc_pair_aligned >>
  imp_res_tac alloc_pair_reads >>
  drule_all alloc_pair_preserves_val_rel >> strip_tac >>
  simp[bc_step_def, combinTheory.APPLY_UPDATE_THM] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  gvs[] >>
  qpat_x_assum ‘val_rel h' wnew (VCons va vd)’ mp_tac >>
  gvs[] >> ONCE_REWRITE_TAC[WORD_OR_COMM] >> simp[]
QED

Theorem bc_hd_refines:
  ∀code s rd rs va vd.
    s.pc < LENGTH code ∧ EL s.pc code = BcHd rd rs ∧
    vtag (s.regs rs) = TAG_PAIR ∧
    s.heap.mem (vptr (s.regs rs)) ≠ VM_FORWARD ∧
    val_rel s.heap (s.regs rs) (VCons va vd) ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧ s'.heap = s.heap ∧
      val_rel s'.heap (s'.regs rd) va
Proof
  rpt strip_tac >>
  fs[val_rel_def] >>
  drule_all val_rel_in_tag_pair_inv >> strip_tac >>
  gvs[] >>
  drule_all val_rel_in_pair_read_inv >> strip_tac >>
  gvs[bc_step_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem bc_tl_refines:
  ∀code s rd rs va vd.
    s.pc < LENGTH code ∧ EL s.pc code = BcTl rd rs ∧
    vtag (s.regs rs) = TAG_PAIR ∧
    s.heap.mem (vptr (s.regs rs)) ≠ VM_FORWARD ∧
    val_rel s.heap (s.regs rs) (VCons va vd) ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧ s'.heap = s.heap ∧
      val_rel s'.heap (s'.regs rd) vd
Proof
  rpt strip_tac >>
  fs[val_rel_def] >>
  drule_all val_rel_in_tag_pair_inv >> strip_tac >>
  gvs[] >>
  drule_all val_rel_in_pair_read_inv >> strip_tac >>
  gvs[bc_step_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem bc_eq_refines:
  ∀code s rd r1 r2 v1 v2.
    s.pc < LENGTH code ∧ EL s.pc code = BcEq rd r1 r2 ∧
    is_scalar_word (s.regs r1) ∧ is_scalar_word (s.regs r2) ∧
    val_rel s.heap (s.regs r1) v1 ∧ val_rel s.heap (s.regs r2) v2 ⇒
    ∃s'.
      bc_step code s = SOME (INL s') ∧
      s'.pc = s.pc + 1 ∧ s'.heap = s.heap ∧
      val_rel s'.heap (s'.regs rd) (VBool (v1 = v2))
Proof
  rpt strip_tac >>
  ‘(s.regs r1 = s.regs r2) ⇔ (v1 = v2)’ by
    (fs[val_rel_def] >> irule val_rel_in_eq_scalar >> metis_tac[]) >>
  rw[bc_step_def, combinTheory.APPLY_UPDATE_THM, val_rel_def, val_rel_in_rules]
QED

(* --- Small pure KL expression subset & end-to-end refinement theorems --- *)

Datatype:
  kl_expr =
    KELit kl_val
  | KEVar num
  | KEAdd kl_expr kl_expr
  | KESub kl_expr kl_expr
  | KEMul kl_expr kl_expr
  | KEHd kl_expr
End

Definition kl_eval_def:
  kl_eval (env:num -> kl_val) (KELit v) = SOME v ∧
  kl_eval env (KEVar r) = SOME (env r) ∧
  kl_eval env (KEAdd e1 e2) =
    (case (kl_eval env e1, kl_eval env e2) of
       (SOME (VNum (NInt x)), SOME (VNum (NInt y))) => SOME (VNum (NInt (x + y)))
     | _ => NONE) ∧
  kl_eval env (KESub e1 e2) =
    (case (kl_eval env e1, kl_eval env e2) of
       (SOME (VNum (NInt x)), SOME (VNum (NInt y))) => SOME (VNum (NInt (x - y)))
     | _ => NONE) ∧
  kl_eval env (KEMul e1 e2) =
    (case (kl_eval env e1, kl_eval env e2) of
       (SOME (VNum (NInt x)), SOME (VNum (NInt y))) => SOME (VNum (NInt (x * y)))
     | _ => NONE) ∧
  kl_eval env (KEHd e) =
    (case kl_eval env e of
       SOME (VCons va _) => SOME va
     | _ => NONE)
End

Definition kl_refines_bc_def:
  kl_refines_bc f code s env e ⇔
    ∃v w h'.
      kl_eval env e = SOME v ∧
      bc_eval f code s = SOME (w, h') ∧
      val_rel h' w v
End

(* Compiled bytecode sequences *)
Definition factor_fold_prog_def:
  factor_fold_prog : bc_instr list =
    [BcLitFix 1 5w; BcMulFix 2 1 0; BcRet 2]
End

Definition factor_expr_prog_def:
  factor_expr_prog : bc_instr list =
    [BcAddFix 3 1 2; BcMulFix 4 0 3; BcRet 4]
End

Definition handle_frame_prog_def:
  handle_frame_prog : bc_instr list =
    [BcHd 1 0; BcRet 1]
End

(* 1. factor_fold: mul 5 x *)
Theorem factor_fold_bc_refines:
  ∀s env x.
    s.pc = 0 ∧
    s.regs 0 = vfix x ∧
    env 0 = VNum (NInt (w2i x)) ∧
    fix_fits x ∧
    -2305843009213693952 ≤ 5 * w2i x ∧ 5 * w2i x < 2305843009213693952 ⇒
    kl_refines_bc 3 factor_fold_prog s env (KEMul (KELit (VNum (NInt 5))) (KEVar 0))
Proof
  rpt strip_tac >>
  ‘fix_fits (5w:word64)’ by (simp[fix_fits_def] >> EVAL_TAC) >>
  ‘w2i (5w:word64) = 5’ by EVAL_TAC >>
  ‘fix_fits (5w * x) ∧ w2i (5w * x) = 5 * w2i x’ by
    (mp_tac (SPECL [“5w:word64”, “x:word64”] fix_fits_mul_w2i) >> simp[]) >>
  ‘EL 0 factor_fold_prog = BcLitFix 1 5w ∧
   EL 1 factor_fold_prog = BcMulFix 2 1 0 ∧
   EL 2 factor_fold_prog = BcRet 2 ∧
   LENGTH factor_fold_prog = 3’ by EVAL_TAC >>
  ‘∃s1. bc_step factor_fold_prog s = SOME (INL s1) ∧
        s1.pc = 1 ∧ s1.heap = s.heap ∧ s1.regs 1 = vfix 5w ∧ s1.regs 0 = vfix x’ by
    (rw[bc_step_def, factor_fold_prog_def, combinTheory.APPLY_UPDATE_THM]) >>
  ‘∃s2. bc_step factor_fold_prog s1 = SOME (INL s2) ∧
        s2.pc = 2 ∧ s2.heap = s.heap ∧ s2.regs 2 = vfix (5w * x)’ by
    (rw[bc_step_def, factor_fold_prog_def, combinTheory.APPLY_UPDATE_THM,
        fix_is_fix, fix_fits_fixval_fix]) >>
  ‘bc_step factor_fold_prog s2 = SOME (INR (vfix (5w * x)))’ by
    (rw[bc_step_def, factor_fold_prog_def]) >>
  ‘bc_eval 3 factor_fold_prog s = SOME (vfix (5w * x), s.heap)’ by
    (PURE_REWRITE_TAC[numLib.num_CONV “3n”, numLib.num_CONV “2n”, numLib.num_CONV “1n”, bc_eval_def] >>
     simp[]) >>
  simp[kl_refines_bc_def, kl_eval_def] >>
  ‘val_rel s.heap (vfix (5w * x)) (VNum (NInt (w2i (5w * x))))’ by
    (irule val_rel_fixnum >> simp[]) >>
  gvs[]
QED

(* 2. factor_expr: mul a (add b c) *)
Theorem factor_expr_bc_refines:
  ∀s env a b c.
    s.pc = 0 ∧
    s.regs 0 = vfix a ∧ s.regs 1 = vfix b ∧ s.regs 2 = vfix c ∧
    env 0 = VNum (NInt (w2i a)) ∧
    env 1 = VNum (NInt (w2i b)) ∧
    env 2 = VNum (NInt (w2i c)) ∧
    fix_fits a ∧ fix_fits b ∧ fix_fits c ∧ fix_fits (b + c) ∧
    -2305843009213693952 ≤ w2i a * (w2i b + w2i c) ∧
    w2i a * (w2i b + w2i c) < 2305843009213693952 ⇒
    kl_refines_bc 3 factor_expr_prog s env (KEMul (KEVar 0) (KEAdd (KEVar 1) (KEVar 2)))
Proof
  rpt strip_tac >>
  ‘w2i (b + c) = w2i b + w2i c’ by (irule fix_fits_add_w2i >> simp[]) >>
  ‘fix_fits (a * (b + c)) ∧ w2i (a * (b + c)) = w2i a * (w2i b + w2i c)’ by
    (mp_tac (SPECL [“a:word64”, “b + c : word64”] fix_fits_mul_w2i) >> simp[]) >>
  ‘EL 0 factor_expr_prog = BcAddFix 3 1 2 ∧
   EL 1 factor_expr_prog = BcMulFix 4 0 3 ∧
   EL 2 factor_expr_prog = BcRet 4 ∧
   LENGTH factor_expr_prog = 3’ by EVAL_TAC >>
  ‘∃s1. bc_step factor_expr_prog s = SOME (INL s1) ∧
        s1.pc = 1 ∧ s1.heap = s.heap ∧ s1.regs 0 = vfix a ∧ s1.regs 3 = vfix (b + c)’ by
    (rw[bc_step_def, factor_expr_prog_def, combinTheory.APPLY_UPDATE_THM,
        fix_is_fix, fix_fits_fixval_fix]) >>
  ‘∃s2. bc_step factor_expr_prog s1 = SOME (INL s2) ∧
        s2.pc = 2 ∧ s2.heap = s.heap ∧ s2.regs 4 = vfix (a * (b + c))’ by
    (rw[bc_step_def, factor_expr_prog_def, combinTheory.APPLY_UPDATE_THM,
        fix_is_fix, fix_fits_fixval_fix]) >>
  ‘bc_step factor_expr_prog s2 = SOME (INR (vfix (a * (b + c))))’ by
    (rw[bc_step_def, factor_expr_prog_def]) >>
  ‘bc_eval 3 factor_expr_prog s = SOME (vfix (a * (b + c)), s.heap)’ by
    (PURE_REWRITE_TAC[numLib.num_CONV “3n”, numLib.num_CONV “2n”, numLib.num_CONV “1n”, bc_eval_def] >>
     simp[]) >>
  simp[kl_refines_bc_def, kl_eval_def] >>
  ‘val_rel s.heap (vfix (a * (b + c))) (VNum (NInt (w2i (a * (b + c)))))’ by
    (irule val_rel_fixnum >> simp[]) >>
  gvs[]
QED

(* 3. handle_frame: hd v *)
Theorem handle_frame_bc_refines:
  ∀s env va vd.
    s.pc = 0 ∧
    env 0 = VCons va vd ∧
    vtag (s.regs 0) = TAG_PAIR ∧
    s.heap.mem (vptr (s.regs 0)) ≠ VM_FORWARD ∧
    val_rel s.heap (s.regs 0) (VCons va vd) ⇒
    kl_refines_bc 2 handle_frame_prog s env (KEHd (KEVar 0))
Proof
  rpt strip_tac >>
  ‘EL 0 handle_frame_prog = BcHd 1 0 ∧
   EL 1 handle_frame_prog = BcRet 1 ∧
   LENGTH handle_frame_prog = 2’ by EVAL_TAC >>
  ‘∃s1.
     bc_step handle_frame_prog s = SOME (INL s1) ∧
     s1.pc = 1 ∧ s1.heap = s.heap ∧
     val_rel s1.heap (s1.regs 1) va’ by
    (mp_tac (SPECL [“handle_frame_prog”, “s:bc_state”, “1n”, “0n”, “va:kl_val”, “vd:kl_val”] bc_hd_refines) >>
     simp[handle_frame_prog_def]) >>
  ‘bc_step handle_frame_prog s1 = SOME (INR (s1.regs 1))’ by
    (rw[bc_step_def, handle_frame_prog_def]) >>
  ‘bc_eval 2 handle_frame_prog s = SOME (s1.regs 1, s.heap)’ by
    (PURE_REWRITE_TAC[numLib.num_CONV “2n”, numLib.num_CONV “1n”, bc_eval_def] >>
     simp[]) >>
  simp[kl_refines_bc_def, kl_eval_def] >> metis_tac[]
QED

val _ = export_theory ();
