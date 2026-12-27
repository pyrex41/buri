(* Shen/0 value refinement relation (val_rel), exact 62-bit fixnum correspondence
   with mathematical integers, allocation preservation, and Cheney GC forwarding
   preservation for shen-jit v0.23.

   Note: `kl_num` and `kl_val` are a self-contained pure subset mirroring
   `buriKLValue$kl_number` (NInt) and `buriKLValue$value` (VNum, VBool, VNil, VCons)
   so `hol4/shen0/` builds cleanly with `Holmake --no_prereqs`. *)
open HolKernel Parse boolLib bossLib;
open wordsTheory integerTheory integer_wordTheory blastLib optionTheory listTheory
     arithmeticTheory buriShen0ValueTheory buriShen0MemTheory;

val _ = new_theory "buriShen0Heap";

(* Pure subset mirroring buriKLValue$kl_number and buriKLValue$value. *)
Datatype:
  kl_num = NInt int
End

Datatype:
  kl_val = VNum kl_num | VBool bool | VNil | VCons kl_val kl_val
End

(* Signed 62-bit fixnum range check matching buriShen0Value.fix_fits_iff. *)
Definition fix_fits_def:
  fix_fits (n:word64) ⇔ (63 >< 61) n = (0w:word3) ∨ (63 >< 61) n = (7w:word3)
End

(* Live-cell region predicates.
   `live_region` tracks 2-word (16-byte) cell boundaries from each semispace base
   so distinct live cells never alias on either word even when bases are 8-byte aligned.
   `heap_region` is the broader bounds predicate used by top-level `val_rel`. *)
Definition live_region_def:
  live_region h to_hp p ⇔
    (in_from h p ∧ p + 16w <=+ h.hp ∧ (w2n p - w2n h.from_base) MOD 16 = 0) ∨
    (in_to h p ∧ p + 16w <=+ to_hp ∧ (w2n p - w2n h.to_base) MOD 16 = 0)
End

Definition heap_region_def:
  heap_region h p ⇔
    (in_from h p ∧ p + 16w <=+ h.hp) ∨ in_to h p
End

(* Region-parameterized inductive value refinement relation.
   Forwarding chains through VM_FORWARD are handled directly by the final rule. *)
Inductive val_rel_in:
  (∀h R n.
    fix_fits n ⇒ val_rel_in h R (vfix n) (VNum (NInt (w2i n)))) ∧
  (∀h R. val_rel_in h R VM_NIL VNil) ∧
  (∀h R. val_rel_in h R VM_TRUE (VBool T)) ∧
  (∀h R. val_rel_in h R VM_FALSE (VBool F)) ∧
  (∀h R p wa wd va vd.
    aligned8 p ∧ pair_no_wrap p ∧ R p ∧
    h.mem p ≠ VM_FORWARD ∧
    h.mem p = wa ∧ h.mem (p + 8w) = wd ∧
    val_rel_in h R wa va ∧ val_rel_in h R wd vd ⇒
    val_rel_in h R (p || TAG_PAIR) (VCons va vd)) ∧
  (∀h R p dst v.
    aligned8 p ∧ pair_no_wrap p ∧ R p ∧
    h.mem p = VM_FORWARD ∧
    h.mem (p + 8w) = dst ∧
    val_rel_in h R dst v ⇒
    val_rel_in h R (p || TAG_PAIR) v)
End

(* Top-level value refinement relation over the semispace heap. *)
Definition val_rel_def:
  val_rel h w v ⇔ val_rel_in h (heap_region h) w v
End

(* Single-root and root-list Cheney forwarding over from-space pairs. *)
Definition s0_gc_copy_root_def:
  s0_gc_copy_root (to_hp:word64) (h:s0_heap) (w:word64) =
    if vtag w ≠ TAG_PAIR then SOME (to_hp, h, w)
    else
      let p = vptr w in
      if h.mem p = VM_FORWARD then SOME (to_hp, h, h.mem (p + 8w))
      else if in_from h p then
        if aligned8 to_hp ∧ h.to_base <=+ to_hp ∧ to_hp + 16w <=+ h.to_end ∧ pair_no_wrap to_hp
        then
          case s0_copy_pair h p to_hp of
            SOME h' => SOME (to_hp + 16w, h', to_hp || TAG_PAIR)
          | NONE => NONE
        else NONE
      else if in_to h p then SOME (to_hp, h, w)
      else NONE
End

Definition s0_gc_copy_roots_def:
  s0_gc_copy_roots to_hp h [] = SOME (to_hp, h, []) ∧
  s0_gc_copy_roots to_hp h (w::ws) =
    case s0_gc_copy_root to_hp h w of
      NONE => NONE
    | SOME (to_hp1, h1, w1) =>
        case s0_gc_copy_roots to_hp1 h1 ws of
          NONE => NONE
        | SOME (to_hp2, h2, ws2) => SOME (to_hp2, h2, w1::ws2)
End

(* --- Fixnum and scalar correspondence lemmas --- *)

Theorem fix_fits_eq_range:
  ∀n:word64. fix_fits n ⇔ -(1w << 61) <= n ∧ n < (1w << 61)
Proof
  simp[fix_fits_def, fix_fits_iff]
QED

Theorem fix_fits_fixval_fix:
  ∀n:word64. fix_fits n ⇒ vfixval (vfix n) = n
Proof
  rw[fix_fits_def] >> metis_tac[fixval_fix]
QED

Theorem val_rel_in_fixnum:
  ∀h R n. fix_fits n ⇒ val_rel_in h R (vfix n) (VNum (NInt (w2i n)))
Proof
  simp[val_rel_in_rules]
QED

Theorem val_rel_fixnum:
  ∀h n. fix_fits n ⇒ val_rel h (vfix n) (VNum (NInt (w2i n)))
Proof
  simp[val_rel_def, val_rel_in_rules]
QED

Theorem fix_fits_w2i_bounds:
  ∀n:word64. fix_fits n ⇒ -2305843009213693952 ≤ w2i n ∧ w2i n < 2305843009213693952
Proof
  rpt strip_tac >>
  ‘w2i (-(1w << 61) : word64) = -2305843009213693952 ∧
   w2i ((1w << 61) : word64) = 2305843009213693952’ by EVAL_TAC >>
  ‘w2i (-(1w << 61) : word64) ≤ w2i n ∧ w2i n < w2i ((1w << 61) : word64)’ by
    (fs[fix_fits_eq_range, integer_wordTheory.WORD_LEi, integer_wordTheory.WORD_LTi]) >>
  intLib.COOPER_TAC
QED

Theorem w2i_bounds_fix_fits:
  ∀z:int.
    -2305843009213693952 ≤ z ∧ z < 2305843009213693952 ⇒
    fix_fits (i2w z : word64) ∧ w2i (i2w z : word64) = z
Proof
  rpt strip_tac >>
  ‘INT_MIN (:64) ≤ z ∧ z ≤ INT_MAX (:64)’ by
    (‘INT_MIN (:64) = -9223372036854775808 ∧ INT_MAX (:64) = 9223372036854775807’ by
       (simp[integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def, dimword_64] >>
        EVAL_TAC) >>
     intLib.COOPER_TAC) >>
  ‘w2i (i2w z : word64) = z’ by simp[integer_wordTheory.w2i_i2w] >>
  ‘w2i (-(1w << 61) : word64) = -2305843009213693952 ∧
   w2i ((1w << 61) : word64) = 2305843009213693952’ by EVAL_TAC >>
  ‘w2i (-(1w << 61) : word64) ≤ w2i (i2w z : word64) ∧
   w2i (i2w z : word64) < w2i ((1w << 61) : word64)’ by intLib.COOPER_TAC >>
  fs[fix_fits_eq_range, integer_wordTheory.WORD_LEi, integer_wordTheory.WORD_LTi]
QED

Theorem fix_fits_add_w2i:
  ∀a b:word64. fix_fits a ∧ fix_fits b ⇒ w2i (a + b) = w2i a + w2i b
Proof
  rpt strip_tac >>
  imp_res_tac fix_fits_w2i_bounds >>
  ‘i2w (w2i a + w2i b) = (a + b : word64)’ by
    simp[integer_wordTheory.word_add_i2w] >>
  ‘INT_MIN (:64) = -9223372036854775808 ∧ INT_MAX (:64) = 9223372036854775807’ by
    (simp[integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def, dimword_64] >>
     EVAL_TAC) >>
  ‘INT_MIN (:64) ≤ w2i a + w2i b ∧ w2i a + w2i b ≤ INT_MAX (:64)’ by
    intLib.COOPER_TAC >>
  metis_tac[integer_wordTheory.w2i_i2w]
QED

Theorem fix_fits_sub_w2i:
  ∀a b:word64. fix_fits a ∧ fix_fits b ⇒ w2i (a - b) = w2i a - w2i b
Proof
  rpt strip_tac >>
  imp_res_tac fix_fits_w2i_bounds >>
  ‘i2w (w2i a - w2i b) = (a - b : word64)’ by
    simp[integer_wordTheory.word_sub_i2w] >>
  ‘INT_MIN (:64) = -9223372036854775808 ∧ INT_MAX (:64) = 9223372036854775807’ by
    (simp[integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def, dimword_64] >>
     EVAL_TAC) >>
  ‘INT_MIN (:64) ≤ w2i a - w2i b ∧ w2i a - w2i b ≤ INT_MAX (:64)’ by
    intLib.COOPER_TAC >>
  metis_tac[integer_wordTheory.w2i_i2w]
QED

Theorem fix_fits_mul_w2i:
  ∀a b:word64.
    -2305843009213693952 ≤ w2i a * w2i b ∧ w2i a * w2i b < 2305843009213693952 ⇒
    fix_fits (a * b) ∧ w2i (a * b) = w2i a * w2i b
Proof
  rpt strip_tac >>
  ‘i2w (w2i a * w2i b) = (a * b : word64)’ by
    simp[integer_wordTheory.word_mul_i2w] >>
  metis_tac[w2i_bounds_fix_fits]
QED

Theorem fix_eq_iff:
  ∀a b:word64. fix_fits a ∧ fix_fits b ⇒ ((vfix a = vfix b) ⇔ (w2i a = w2i b))
Proof
  rpt strip_tac >> eq_tac
  >- (strip_tac >>
      ‘vfixval (vfix a) = vfixval (vfix b)’ by simp[] >>
      ‘vfixval (vfix a) = a ∧ vfixval (vfix b) = b’ by metis_tac[fix_fits_fixval_fix] >>
      gvs[])
  >- (strip_tac >>
      ‘a = b’ by metis_tac[integer_wordTheory.w2i_11] >>
      simp[])
QED

(* --- Tag disjointness & inversion lemmas --- *)

Theorem imm_tags_disjoint:
  (∀n:word64. vfix n ≠ VM_NIL ∧ vfix n ≠ VM_TRUE ∧ vfix n ≠ VM_FALSE ∧ vfix n ≠ VM_FORWARD) ∧
  (∀p:word64. aligned8 p ⇒
     p || TAG_PAIR ≠ VM_NIL ∧ p || TAG_PAIR ≠ VM_TRUE ∧
     p || TAG_PAIR ≠ VM_FALSE ∧ p || TAG_PAIR ≠ VM_FORWARD ∧
     (∀n:word64. p || TAG_PAIR ≠ vfix n)) ∧
  VM_NIL ≠ VM_TRUE ∧ VM_NIL ≠ VM_FALSE ∧ VM_NIL ≠ VM_FORWARD ∧
  VM_TRUE ≠ VM_FALSE ∧ VM_TRUE ≠ VM_FORWARD ∧ VM_FALSE ≠ VM_FORWARD
Proof
  simp[vfix_def, VM_NIL_def, VM_TRUE_def, VM_FALSE_def, VM_FORWARD_def,
       TAG_PAIR_def, aligned8_def] >>
  BBLAST_TAC
QED

Theorem val_rel_in_not_forward:
  ∀h R w v. val_rel_in h R w v ⇒ w ≠ VM_FORWARD
Proof
  ho_match_mp_tac val_rel_in_ind >>
  simp[imm_tags_disjoint]
QED

Theorem val_rel_in_fix_inv:
  ∀h R n v. fix_fits n ⇒ (val_rel_in h R (vfix n) v ⇔ v = VNum (NInt (w2i n)))
Proof
  rpt strip_tac >> eq_tac
  >- (ONCE_REWRITE_TAC[val_rel_in_cases] >> rpt strip_tac >>
      gvs[imm_tags_disjoint] >>
      TRY (fs[vfix_def, TAG_PAIR_def, aligned8_def] >> BBLAST_TAC >> NO_TAC) >>
      ‘vfixval (vfix n) = vfixval (vfix n')’ by simp[] >>
      ‘vfixval (vfix n) = n ∧ vfixval (vfix n') = n'’ by
        (conj_tac >> irule fix_fits_fixval_fix >> simp[]) >>
      gvs[])
  >- simp[val_rel_in_rules]
QED

Theorem val_rel_in_nil_inv:
  ∀h R v. val_rel_in h R VM_NIL v ⇔ v = VNil
Proof
  rpt strip_tac >> eq_tac
  >- (ONCE_REWRITE_TAC[val_rel_in_cases] >> rpt strip_tac >>
      gvs[imm_tags_disjoint] >>
      fs[VM_NIL_def, TAG_PAIR_def, aligned8_def] >> BBLAST_TAC)
  >- simp[val_rel_in_rules]
QED

Theorem val_rel_in_true_inv:
  ∀h R v. val_rel_in h R VM_TRUE v ⇔ v = VBool T
Proof
  rpt strip_tac >> eq_tac
  >- (ONCE_REWRITE_TAC[val_rel_in_cases] >> rpt strip_tac >>
      gvs[imm_tags_disjoint] >>
      fs[VM_TRUE_def, TAG_PAIR_def, aligned8_def] >> BBLAST_TAC)
  >- simp[val_rel_in_rules]
QED

Theorem val_rel_in_false_inv:
  ∀h R v. val_rel_in h R VM_FALSE v ⇔ v = VBool F
Proof
  rpt strip_tac >> eq_tac
  >- (ONCE_REWRITE_TAC[val_rel_in_cases] >> rpt strip_tac >>
      gvs[imm_tags_disjoint] >>
      fs[VM_FALSE_def, TAG_PAIR_def, aligned8_def] >> BBLAST_TAC)
  >- simp[val_rel_in_rules]
QED

Theorem aligned8_pair_eq_imp:
  ∀p q:word64. aligned8 p ∧ aligned8 q ∧ p || TAG_PAIR = q || TAG_PAIR ⇒ p = q
Proof
  simp[aligned8_def, TAG_PAIR_def] >> BBLAST_TAC
QED

Theorem val_rel_in_pair_read_inv:
  ∀h R p v.
    aligned8 p ∧ pair_no_wrap p ∧ h.mem p ≠ VM_FORWARD ∧
    val_rel_in h R (p || TAG_PAIR) v ⇒
    ∃va vd.
      v = VCons va vd ∧
      R p ∧
      val_rel_in h R (h.mem p) va ∧
      val_rel_in h R (h.mem (p + 8w)) vd
Proof
  rpt strip_tac >>
  qpat_x_assum ‘val_rel_in _ _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE[val_rel_in_cases]) >>
  gvs[imm_tags_disjoint] >>
  TRY (fs[vfix_def, VM_NIL_def, VM_TRUE_def, VM_FALSE_def, TAG_PAIR_def, aligned8_def] >>
       BBLAST_TAC >> NO_TAC) >>
  ‘p = p'’ by
    (irule aligned8_pair_eq_imp >> simp[] >>
     qpat_x_assum ‘_ || _ = _ || _’ mp_tac >>
     simp[aligned8_def, TAG_PAIR_def] >> BBLAST_TAC) >>
  gvs[]
QED

Theorem val_rel_in_pair_fwd_inv:
  ∀h R p v.
    aligned8 p ∧ pair_no_wrap p ∧ h.mem p = VM_FORWARD ∧
    val_rel_in h R (p || TAG_PAIR) v ⇒
    R p ∧ val_rel_in h R (h.mem (p + 8w)) v
Proof
  rpt strip_tac >>
  qpat_x_assum ‘val_rel_in _ _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE[val_rel_in_cases]) >>
  gvs[imm_tags_disjoint] >>
  TRY (fs[vfix_def, VM_NIL_def, VM_TRUE_def, VM_FALSE_def, TAG_PAIR_def, aligned8_def] >>
       BBLAST_TAC >> NO_TAC) >>
  ‘p = p'’ by
    (irule aligned8_pair_eq_imp >> simp[] >>
     qpat_x_assum ‘_ || _ = _ || _’ mp_tac >>
     simp[aligned8_def, TAG_PAIR_def] >> BBLAST_TAC) >>
  gvs[]
QED

(* Scalar equality correspondence for fixnums, booleans, and nil. *)
Definition is_scalar_word_def:
  is_scalar_word (w:word64) ⇔
    (∃n. fix_fits n ∧ w = vfix n) ∨ w = VM_NIL ∨ w = VM_TRUE ∨ w = VM_FALSE
End

Theorem val_rel_in_eq_scalar:
  ∀h R w1 w2 v1 v2.
    is_scalar_word w1 ∧ is_scalar_word w2 ∧
    val_rel_in h R w1 v1 ∧ val_rel_in h R w2 v2 ⇒
    ((w1 = w2) ⇔ (v1 = v2))
Proof
  rw[is_scalar_word_def] >>
  gvs[val_rel_in_fix_inv, val_rel_in_nil_inv, val_rel_in_true_inv, val_rel_in_false_inv,
      imm_tags_disjoint, fix_eq_iff]
QED

(* --- General monotonicity & forwarding-extension transfer theorem --- *)

Theorem val_rel_in_mono:
  ∀h R1 w v.
    val_rel_in h R1 w v ⇒
    ∀h' R2.
      (∀q. R1 q ⇒ R2 q) ∧
      (∀q. R1 q ∧ aligned8 q ∧ pair_no_wrap q ⇒
           h'.mem q = h.mem q ∧ h'.mem (q + 8w) = h.mem (q + 8w)) ⇒
      val_rel_in h' R2 w v
Proof
  ho_match_mp_tac val_rel_in_ind >> rpt strip_tac
  >- simp[val_rel_in_rules]
  >- simp[val_rel_in_rules]
  >- simp[val_rel_in_rules]
  >- simp[val_rel_in_rules]
  >- (‘h'.mem p = h.mem p ∧ h'.mem (p + 8w) = h.mem (p + 8w)’ by
        (first_assum (qspec_then ‘p’ mp_tac) >> simp[]) >>
      irule (cj 5 val_rel_in_rules) >> simp[] >>
      rpt (first_x_assum (qspecl_then [‘h'’, ‘R2’] mp_tac)) >>
      metis_tac[])
  >- (‘h'.mem p = h.mem p ∧ h'.mem (p + 8w) = h.mem (p + 8w)’ by
        (first_assum (qspec_then ‘p’ mp_tac) >> simp[]) >>
      irule (cj 6 val_rel_in_rules) >> simp[] >>
      metis_tac[])
QED

Theorem val_rel_in_fwd_ext:
  ∀h R1 w v.
    val_rel_in h R1 w v ⇒
    ∀h' R2.
      (∀q. R1 q ⇒ R2 q) ∧
      (∀q. R1 q ∧ aligned8 q ∧ pair_no_wrap q ∧ h.mem q = VM_FORWARD ⇒
           h'.mem q = VM_FORWARD ∧ h'.mem (q + 8w) = h.mem (q + 8w)) ∧
      (∀q. R1 q ∧ aligned8 q ∧ pair_no_wrap q ∧ h.mem q ≠ VM_FORWARD ⇒
           (h'.mem q = h.mem q ∧ h'.mem (q + 8w) = h.mem (q + 8w)) ∨
           (∃dst.
             aligned8 dst ∧ pair_no_wrap dst ∧ R2 dst ∧
             h'.mem q = VM_FORWARD ∧
             h'.mem (q + 8w) = dst || TAG_PAIR ∧
             h'.mem dst = h.mem q ∧
             h'.mem (dst + 8w) = h.mem (q + 8w) ∧
             h'.mem dst ≠ VM_FORWARD)) ⇒
      val_rel_in h' R2 w v
Proof
  ho_match_mp_tac val_rel_in_ind >> rpt strip_tac
  >- simp[val_rel_in_rules]
  >- simp[val_rel_in_rules]
  >- simp[val_rel_in_rules]
  >- simp[val_rel_in_rules]
  >- (qpat_assum ‘∀q. R1 q ∧ _ ∧ _ ∧ h.mem q ≠ VM_FORWARD ⇒ _’ (qspec_then ‘p’ mp_tac) >>
      impl_tac >- simp[] >> strip_tac
      >- (irule (cj 5 val_rel_in_rules) >> simp[] >> metis_tac[])
      >- (irule (cj 6 val_rel_in_rules) >> simp[] >>
          irule (cj 5 val_rel_in_rules) >> simp[] >> metis_tac[]))
  >- (qpat_assum ‘∀q. R1 q ∧ _ ∧ _ ∧ h.mem q = VM_FORWARD ⇒ _’ (qspec_then ‘p’ mp_tac) >>
      impl_tac >- simp[] >> strip_tac >>
      irule (cj 6 val_rel_in_rules) >> simp[] >> metis_tac[])
QED

(* --- Allocation preservation theorems --- *)

Theorem stride16_disjoint:
  ∀base p q:word64.
    base <=+ p ∧ base <=+ q ∧ pair_no_wrap p ∧ pair_no_wrap q ∧
    (w2n p - w2n base) MOD 16 = 0 ∧ (w2n q - w2n base) MOD 16 = 0 ∧ p ≠ q ⇒
    q ≠ p ∧ q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w
Proof
  gen_tac >> gen_tac >> gen_tac >> strip_tac >>
  imp_res_tac pair_no_wrap_w2n_add >>
  fs[WORD_LS] >>
  ‘w2n p - w2n base = 16 * ((w2n p - w2n base) DIV 16) ∧
   w2n q - w2n base = 16 * ((w2n q - w2n base) DIV 16)’ by
    (mp_tac (MATCH_MP arithmeticTheory.DIVISION (DECIDE “0 < 16n”)) >>
     disch_then (fn th =>
       ASSUME_TAC (CONJUNCT1 (SPEC “w2n (p:word64) - w2n (base:word64)” th)) >>
       ASSUME_TAC (CONJUNCT1 (SPEC “w2n (q:word64) - w2n (base:word64)” th))) >>
     simp[arithmeticTheory.MULT_COMM]) >>
  ‘w2n p ≠ w2n q’ by metis_tac[w2n_11] >>
  ‘(w2n p - w2n base) DIV 16 ≠ (w2n q - w2n base) DIV 16’ by
    (strip_tac >> decide_tac) >>
  ‘w2n p + 16 ≤ w2n q ∨ w2n q + 16 ≤ w2n p’ by decide_tac >>
  mp_tac (SPECL [“p:word64”, “q:word64”] non_overlapping_pair_disjoint) >>
  simp[WORD_LS]
QED

Theorem live_region_non_overlapping:
  ∀h to_hp. spaces_disjoint h ⇒ pairs_non_overlapping (live_region h to_hp)
Proof
  gen_tac >> gen_tac >> strip_tac >>
  simp[pairs_non_overlapping_def, live_region_def] >>
  rpt strip_tac >>
  TRY (imp_res_tac from_to_pair_disjoint >> metis_tac[]) >>
  TRY (mp_tac (SPECL [“h.from_base”, “p:word64”, “q:word64”] stride16_disjoint) >>
       fs[in_from_def] >> metis_tac[]) >>
  TRY (mp_tac (SPECL [“h.to_base”, “p:word64”, “q:word64”] stride16_disjoint) >>
       fs[in_to_def] >> metis_tac[])
QED

Theorem s0_alloc_pair_inv:
  ∀h wa wd h' wnew.
    s0_alloc_pair h wa wd = SOME (h', wnew) ⇒
    h'.from_base = h.from_base ∧ h'.from_end = h.from_end ∧
    h'.to_base = h.to_base ∧ h'.to_end = h.to_end ∧
    h'.hp = h.hp + 16w ∧ wnew = h.hp || TAG_PAIR ∧
    aligned8 h.hp ∧ h.from_base <=+ h.hp ∧ h.hp + 16w <=+ h.limit ∧
    h.limit <=+ h.from_end ∧ pair_no_wrap h.hp
Proof
  rpt strip_tac >>
  qpat_x_assum ‘s0_alloc_pair _ _ _ = _’ mp_tac >>
  simp[s0_alloc_pair_def] >>
  Cases_on ‘aligned8 h.hp ∧ h.from_base <=+ h.hp ∧ h.hp + 16w <=+ h.limit ∧
            h.limit <=+ h.from_end ∧ pair_no_wrap h.hp’ >>
  simp[] >> strip_tac >> gvs[]
QED

Theorem s0_copy_pair_inv:
  ∀h p dst h'.
    s0_copy_pair h p dst = SOME h' ⇒
    h'.from_base = h.from_base ∧ h'.from_end = h.from_end ∧
    h'.to_base = h.to_base ∧ h'.to_end = h.to_end ∧ h'.hp = h.hp ∧
    aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧
    spaces_disjoint h ∧ h.mem p ≠ VM_FORWARD
Proof
  rpt strip_tac >>
  qpat_x_assum ‘s0_copy_pair _ _ _ = _’ mp_tac >>
  simp[s0_copy_pair_def] >>
  Cases_on ‘aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧
            spaces_disjoint h ∧ h.mem p ≠ VM_FORWARD’ >>
  simp[] >> strip_tac >> gvs[]
QED

Theorem alloc_pair_preserves_val_rel_in:
  ∀h to_hp wa wd h' wnew va vd.
    spaces_disjoint h ∧
    (w2n h.hp - w2n h.from_base) MOD 16 = 0 ∧
    s0_alloc_pair h wa wd = SOME (h', wnew) ∧
    val_rel_in h (live_region h to_hp) wa va ∧
    val_rel_in h (live_region h to_hp) wd vd ⇒
    (∀w v. val_rel_in h (live_region h to_hp) w v ⇒
           val_rel_in h' (live_region h' to_hp) w v) ∧
    val_rel_in h' (live_region h' to_hp) wnew (VCons va vd)
Proof
  rpt strip_tac >>
  imp_res_tac s0_alloc_pair_inv >>
  imp_res_tac pair_no_wrap_w2n_add >>
  ‘∀q. live_region h to_hp q ⇒ live_region h' to_hp q’ by
    (gen_tac >> simp[live_region_def] >> strip_tac
     >- (DISJ1_TAC >> fs[in_from_def] >> imp_res_tac pair_no_wrap_w2n_add >>
         fs[WORD_LS] >> decide_tac)
     >- (DISJ2_TAC >> fs[in_to_def])) >>
  ‘∀q. live_region h to_hp q ∧ aligned8 q ∧ pair_no_wrap q ⇒
       h'.mem q = h.mem q ∧ h'.mem (q + 8w) = h.mem (q + 8w)’ by
    (gen_tac >> simp[live_region_def] >> strip_tac
     >- (imp_res_tac pair_no_wrap_w2n_add >>
         ‘q ≠ h.hp ∧ q ≠ h.hp + 8w ∧ q + 8w ≠ h.hp ∧ q + 8w ≠ h.hp + 8w’ by
           (fs[WORD_LS] >> rpt conj_tac >>
            disch_then (ASSUME_TAC o AP_TERM “w2n:word64 -> num”) >>
            fs[] >> decide_tac) >>
         metis_tac[alloc_pair_preserves_other])
     >- (‘in_from h h.hp’ by
           (simp[in_from_def, WORD_LS] >> fs[WORD_LS] >> decide_tac) >>
         drule_all from_to_pair_disjoint >> strip_tac >>
         metis_tac[alloc_pair_preserves_other])) >>
  ‘∀w v. val_rel_in h (live_region h to_hp) w v ⇒
         val_rel_in h' (live_region h' to_hp) w v’ by
    metis_tac[val_rel_in_mono] >>
  simp[] >>
  imp_res_tac alloc_pair_reads >>
  ‘h'.mem h.hp ≠ VM_FORWARD’ by metis_tac[val_rel_in_not_forward] >>
  ‘live_region h' to_hp h.hp’ by
    (simp[live_region_def, in_from_def, WORD_LS] >> fs[WORD_LS] >> decide_tac) >>
  ONCE_REWRITE_TAC[WORD_OR_COMM] >>
  irule (cj 5 val_rel_in_rules) >> simp[] >>
  metis_tac[]
QED

Theorem alloc_pair_preserves_val_rel:
  ∀h wa wd h' wnew va vd.
    spaces_disjoint h ∧
    s0_alloc_pair h wa wd = SOME (h', wnew) ∧
    val_rel h wa va ∧
    val_rel h wd vd ⇒
    (∀w v. val_rel h w v ⇒ val_rel h' w v) ∧
    val_rel h' wnew (VCons va vd)
Proof
  rw[val_rel_def] >>
  imp_res_tac s0_alloc_pair_inv >>
  imp_res_tac pair_no_wrap_w2n_add >>
  ‘∀q. heap_region h q ⇒ heap_region h' q’ by
    (gen_tac >> simp[heap_region_def] >> strip_tac
     >- (DISJ1_TAC >> fs[in_from_def] >> imp_res_tac pair_no_wrap_w2n_add >>
         fs[WORD_LS] >> decide_tac)
     >- (DISJ2_TAC >> fs[in_to_def])) >>
  ‘∀q. heap_region h q ∧ aligned8 q ∧ pair_no_wrap q ⇒
       h'.mem q = h.mem q ∧ h'.mem (q + 8w) = h.mem (q + 8w)’ by
    (gen_tac >> simp[heap_region_def] >> strip_tac
     >- (imp_res_tac pair_no_wrap_w2n_add >>
         ‘q ≠ h.hp ∧ q ≠ h.hp + 8w ∧ q + 8w ≠ h.hp ∧ q + 8w ≠ h.hp + 8w’ by
           (fs[WORD_LS] >> rpt conj_tac >>
            disch_then (ASSUME_TAC o AP_TERM “w2n:word64 -> num”) >>
            fs[] >> decide_tac) >>
         metis_tac[alloc_pair_preserves_other])
     >- (‘in_from h h.hp’ by
           (simp[in_from_def, WORD_LS] >>
            imp_res_tac pair_no_wrap_w2n_add >>
            fs[WORD_LS] >> decide_tac) >>
         drule_all from_to_pair_disjoint >> strip_tac >>
         metis_tac[alloc_pair_preserves_other])) >>
  ‘∀w v. val_rel_in h (heap_region h) w v ⇒ val_rel_in h' (heap_region h') w v’ by
    metis_tac[val_rel_in_mono] >>
  simp[] >>
  imp_res_tac alloc_pair_reads >>
  ‘h'.mem h.hp ≠ VM_FORWARD’ by metis_tac[val_rel_in_not_forward] >>
  ‘heap_region h' h.hp’ by
    (simp[heap_region_def, in_from_def] >>
     rpt (pop_assum mp_tac) >> simp[WORD_LS] >> decide_tac) >>
  ONCE_REWRITE_TAC[WORD_OR_COMM] >>
  irule (cj 5 val_rel_in_rules) >> simp[] >>
  metis_tac[]
QED

(* --- Cheney forwarding preservation theorems --- *)

Theorem forward_pair_preserves_val_rel_in:
  ∀h to_hp p h'.
    (w2n to_hp - w2n h.to_base) MOD 16 = 0 ∧
    (w2n p - w2n h.from_base) MOD 16 = 0 ∧
    p + 16w <=+ h.hp ∧
    s0_copy_pair h p to_hp = SOME h' ⇒
    (∀w v. val_rel_in h (live_region h to_hp) w v ⇒
           val_rel_in h' (live_region h' (to_hp + 16w)) w v) ∧
    (∀v. val_rel_in h (live_region h to_hp) (p || TAG_PAIR) v ⇒
         val_rel_in h' (live_region h' (to_hp + 16w)) (to_hp || TAG_PAIR) v ∧
         val_rel_in h' (live_region h' (to_hp + 16w)) (p || TAG_PAIR) v)
Proof
  gen_tac >> gen_tac >> gen_tac >> gen_tac >> strip_tac >>
  imp_res_tac s0_copy_pair_inv >>
  ‘pair_no_wrap p ∧ pair_no_wrap to_hp’ by fs[in_from_def, in_to_def] >>
  imp_res_tac pair_no_wrap_w2n_add >>
  imp_res_tac copy_pair_reads >>
  ‘∀q. live_region h to_hp q ⇒ live_region h' (to_hp + 16w) q’ by
    (gen_tac >> simp[live_region_def] >> strip_tac
     >- (DISJ1_TAC >> fs[in_from_def])
     >- (DISJ2_TAC >> fs[in_to_def] >> imp_res_tac pair_no_wrap_w2n_add >>
         fs[WORD_LS] >> decide_tac)) >>
  ‘live_region h' (to_hp + 16w) to_hp’ by
    (simp[live_region_def, in_to_def] >> fs[in_to_def]) >>
  ‘∀q. live_region h to_hp q ∧ aligned8 q ∧ pair_no_wrap q ⇒
       q ≠ to_hp ∧ q ≠ to_hp + 8w ∧ q + 8w ≠ to_hp ∧ q + 8w ≠ to_hp + 8w’ by
    (gen_tac >> simp[live_region_def] >> strip_tac
     >- (imp_res_tac from_to_pair_disjoint >> metis_tac[])
     >- (imp_res_tac pair_no_wrap_w2n_add >>
         fs[WORD_LS] >> rpt conj_tac >>
         disch_then (ASSUME_TAC o AP_TERM “w2n:word64 -> num”) >>
         fs[] >> decide_tac)) >>
  ‘∀q. live_region h to_hp q ∧ q ≠ p ⇒
       q ≠ p ∧ q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w’ by
    (gen_tac >> strip_tac >>
     drule live_region_non_overlapping >>
     simp[pairs_non_overlapping_def] >> strip_tac >>
     ‘live_region h to_hp p’ by (simp[live_region_def]) >>
     metis_tac[]) >>
  ‘∀q. live_region h to_hp q ∧ aligned8 q ∧ pair_no_wrap q ∧ h.mem q = VM_FORWARD ⇒
       h'.mem q = VM_FORWARD ∧ h'.mem (q + 8w) = h.mem (q + 8w)’ by
    (gen_tac >> strip_tac >>
     ‘q ≠ p’ by (strip_tac >> gvs[]) >>
     ‘q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w’ by
       (qpat_assum ‘∀q. live_region h to_hp q ∧ q ≠ p ⇒ _’ (qspec_then ‘q’ mp_tac) >> simp[]) >>
     ‘q ≠ to_hp ∧ q ≠ to_hp + 8w ∧ q + 8w ≠ to_hp ∧ q + 8w ≠ to_hp + 8w’ by
       (qpat_assum ‘∀q. live_region h to_hp q ∧ aligned8 q ∧ pair_no_wrap q ⇒ _’ (qspec_then ‘q’ mp_tac) >> simp[]) >>
     conj_tac >>
     (mp_tac (SPECL [“h:s0_heap”, “p:word64”, “to_hp:word64”, “h':s0_heap”] (GEN_ALL copy_pair_preserves_other)) >>
      simp[])) >>
  ‘∀q. live_region h to_hp q ∧ aligned8 q ∧ pair_no_wrap q ∧ h.mem q ≠ VM_FORWARD ⇒
       (h'.mem q = h.mem q ∧ h'.mem (q + 8w) = h.mem (q + 8w)) ∨
       (∃dst.
          aligned8 dst ∧ pair_no_wrap dst ∧ live_region h' (to_hp + 16w) dst ∧
          h'.mem q = VM_FORWARD ∧
          h'.mem (q + 8w) = dst || TAG_PAIR ∧
          h'.mem dst = h.mem q ∧
          h'.mem (dst + 8w) = h.mem (q + 8w) ∧
          h'.mem dst ≠ VM_FORWARD)’ by
    (gen_tac >> strip_tac >>
     Cases_on ‘q = p’
     >- (DISJ2_TAC >> qexists_tac ‘to_hp’ >> gvs[])
     >- (DISJ1_TAC >>
         ‘q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w’ by
           (qpat_assum ‘∀q. live_region h to_hp q ∧ q ≠ p ⇒ _’ (qspec_then ‘q’ mp_tac) >> simp[]) >>
         ‘q ≠ to_hp ∧ q ≠ to_hp + 8w ∧ q + 8w ≠ to_hp ∧ q + 8w ≠ to_hp + 8w’ by
           (qpat_assum ‘∀q. live_region h to_hp q ∧ aligned8 q ∧ pair_no_wrap q ⇒ _’ (qspec_then ‘q’ mp_tac) >> simp[]) >>
         conj_tac >>
         (mp_tac (SPECL [“h:s0_heap”, “p:word64”, “to_hp:word64”, “h':s0_heap”] (GEN_ALL copy_pair_preserves_other)) >>
          simp[]))) >>
  ‘∀w v. val_rel_in h (live_region h to_hp) w v ⇒
         val_rel_in h' (live_region h' (to_hp + 16w)) w v’ by
    (rpt strip_tac >>
     drule val_rel_in_fwd_ext >>
     disch_then (qspecl_then [‘h'’, ‘live_region h' (to_hp + 16w)’] irule) >>
     rpt conj_tac
     >- (first_assum ACCEPT_TAC)
     >- (first_assum ACCEPT_TAC)
     >- (first_assum ACCEPT_TAC)) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  gen_tac >> strip_tac >>
  ‘val_rel_in h' (live_region h' (to_hp + 16w)) (p || TAG_PAIR) v’ by
    (first_assum irule >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (SPECL [“h':s0_heap”, “live_region h' (to_hp + 16w)”, “p:word64”, “v:kl_val”]
        val_rel_in_pair_fwd_inv) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >>
      qpat_assum ‘h'.mem (p + 8w) = _’ (fn th =>
        qpat_x_assum ‘val_rel_in h' (live_region h' (to_hp + 16w)) (h'.mem (p + 8w)) v’
          (mp_tac o REWRITE_RULE[th])) >>
      ONCE_REWRITE_TAC[WORD_OR_COMM] >> disch_then ACCEPT_TAC)
  >- (first_assum ACCEPT_TAC)
QED

Theorem forward_pair_preserves_val_rel:
  ∀h dst p h'.
    (w2n dst - w2n h.to_base) MOD 16 = 0 ∧
    (w2n p - w2n h.from_base) MOD 16 = 0 ∧
    p + 16w <=+ h.hp ∧
    s0_copy_pair h p dst = SOME h' ⇒
    (∀w v. val_rel_in h (live_region h dst) w v ⇒ val_rel h' w v) ∧
    (∀v. val_rel_in h (live_region h dst) (p || TAG_PAIR) v ⇒
         val_rel h' (dst || TAG_PAIR) v ∧ val_rel h' (p || TAG_PAIR) v)
Proof
  gen_tac >> gen_tac >> gen_tac >> gen_tac >> strip_tac >>
  drule_all forward_pair_preserves_val_rel_in >> strip_tac >>
  ‘∀q. live_region h' (dst + 16w) q ⇒ heap_region h' q’ by
    (gen_tac >> simp[live_region_def, heap_region_def] >> strip_tac >> simp[]) >>
  ‘∀w v. val_rel_in h' (live_region h' (dst + 16w)) w v ⇒ val_rel h' w v’ by
    (rpt strip_tac >> simp[val_rel_def] >>
     drule val_rel_in_mono >>
     disch_then (qspecl_then [‘h'’, ‘heap_region h'’] irule) >>
     simp[]) >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* --- Root-list Cheney GC forwarding preservation --- *)

Theorem aligned8_vptr_pair_comm:
  ∀p:word64. aligned8 p ⇒ vptr (TAG_PAIR || p) = p
Proof
  simp[aligned8_def, vptr_def, TAG_PAIR_def] >> BBLAST_TAC
QED

Theorem val_rel_in_tag_pair_inv:
  ∀h R w v.
    vtag w = TAG_PAIR ∧ val_rel_in h R w v ⇒
    ∃q. aligned8 q ∧ pair_no_wrap q ∧ R q ∧ w = q || TAG_PAIR ∧ vptr w = q
Proof
  rpt strip_tac >>
  qpat_x_assum ‘val_rel_in _ _ _ _’
    (strip_assume_tac o ONCE_REWRITE_RULE[val_rel_in_cases]) >>
  gvs[vtag_def, vfix_def, VM_NIL_def, VM_TRUE_def, VM_FALSE_def, TAG_PAIR_def] >>
  TRY (qpat_x_assum ‘_ && _ = _’ mp_tac >> BBLAST_TAC >> NO_TAC) >>
  ‘vptr (p || 3w) = p’ by
    (mp_tac (SPEC “p:word64” aligned8_pair_ptr_tag) >> simp[TAG_PAIR_def]) >>
  simp[]
QED

Theorem gc_copy_root_preserves_val_rel:
  ∀to_hp h w to_hp' h' w' v.
    spaces_disjoint h ∧
    (w2n to_hp - w2n h.to_base) MOD 16 = 0 ∧
    h.to_base <=+ to_hp ∧
    s0_gc_copy_root to_hp h w = SOME (to_hp', h', w') ∧
    val_rel_in h (live_region h to_hp) w v ⇒
    spaces_disjoint h' ∧
    h'.from_base = h.from_base ∧ h'.from_end = h.from_end ∧
    h'.to_base = h.to_base ∧ h'.to_end = h.to_end ∧ h'.hp = h.hp ∧
    (w2n to_hp' - w2n h'.to_base) MOD 16 = 0 ∧
    h'.to_base <=+ to_hp' ∧
    to_hp <=+ to_hp' ∧
    (∀w2 v2. val_rel_in h (live_region h to_hp) w2 v2 ⇒
             val_rel_in h' (live_region h' to_hp') w2 v2) ∧
    val_rel_in h' (live_region h' to_hp') w' v
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum ‘s0_gc_copy_root _ _ _ = _’ mp_tac >>
  simp[s0_gc_copy_root_def] >>
  Cases_on ‘vtag w = TAG_PAIR’ >> simp[]
  >- (drule_all val_rel_in_tag_pair_inv >> strip_tac >>
      Cases_on ‘h.mem (vptr w) = VM_FORWARD’ >> simp[]
      >- (strip_tac >> gvs[] >>
          drule_all val_rel_in_pair_fwd_inv >> simp[])
      >- (Cases_on ‘in_from h (vptr w)’ >> simp[]
          >- (Cases_on ‘aligned8 to_hp ∧ h.to_base <=+ to_hp ∧
                        to_hp + 16w <=+ h.to_end ∧ pair_no_wrap to_hp’ >> simp[] >>
              Cases_on ‘s0_copy_pair h (vptr w) to_hp’ >> simp[] >>
              strip_tac >> gvs[] >>
              imp_res_tac s0_copy_pair_inv >>
              ‘spaces_disjoint h'’ by fs[spaces_disjoint_def] >>
              imp_res_tac pair_no_wrap_w2n_add >>
              ‘to_hp <=+ to_hp + 16w ∧ h.to_base <=+ to_hp + 16w’ by
                (fs[WORD_LS] >> decide_tac) >>
              ‘(w2n to_hp + 16 - w2n h.to_base) MOD 16 = 0’ by
                (‘w2n to_hp + 16 - w2n h.to_base = (w2n to_hp - w2n h.to_base) + 16’ by
                   (fs[WORD_LS] >> decide_tac) >>
                 pop_assum (fn th => REWRITE_TAC[th]) >>
                 simp[arithmeticTheory.ADD_MODULUS_LEFT]) >>
              ‘(w2n (to_hp + 16w) - w2n h.to_base) MOD 16 = 0’ by simp[] >>
              ‘(w2n q - w2n h.from_base) MOD 16 = 0 ∧ q + 16w <=+ h.hp’ by
                (fs[live_region_def] >>
                 imp_res_tac from_to_pair_disjoint >> gvs[]) >>
              mp_tac (SPECL [“h:s0_heap”, “to_hp:word64”, “q:word64”, “h':s0_heap”]
                forward_pair_preserves_val_rel_in) >>
              simp[] >> strip_tac >>
              ‘val_rel_in h (live_region h to_hp) (q || TAG_PAIR) v’ by
                (qpat_assum ‘val_rel_in h (live_region h to_hp) _ v’ mp_tac >>
                 ONCE_REWRITE_TAC[WORD_OR_COMM] >> simp[]) >>
              ‘val_rel_in h' (live_region h' (to_hp + 16w)) (to_hp || TAG_PAIR) v’ by
                (first_x_assum (qspec_then ‘v’ mp_tac) >> simp[]) >>
              rpt conj_tac >>
              TRY (first_assum ACCEPT_TAC) >>
              TRY (simp[] >> NO_TAC) >>
              qpat_x_assum ‘val_rel_in h' (live_region h' (to_hp + 16w)) (to_hp || TAG_PAIR) v’ mp_tac >>
              ONCE_REWRITE_TAC[WORD_OR_COMM] >> simp[])
          >- (Cases_on ‘in_to h (vptr w)’ >> simp[] >>
              strip_tac >> gvs[] >>
              qpat_assum ‘val_rel_in h (live_region h to_hp) _ v’ mp_tac >>
              ONCE_REWRITE_TAC[WORD_OR_COMM] >> simp[])))
  >- (strip_tac >> gvs[])
QED

Theorem gc_copy_roots_preserves_val_rel:
  ∀ws vs to_hp h0 to_hp' h' ws'.
    spaces_disjoint h0 ∧
    (w2n to_hp - w2n h0.to_base) MOD 16 = 0 ∧
    h0.to_base <=+ to_hp ∧
    s0_gc_copy_roots to_hp h0 ws = SOME (to_hp', h', ws') ∧
    LIST_REL (val_rel_in h0 (live_region h0 to_hp)) ws vs ⇒
    spaces_disjoint h' ∧
    h'.from_base = h0.from_base ∧ h'.from_end = h0.from_end ∧
    h'.to_base = h0.to_base ∧ h'.to_end = h0.to_end ∧ h'.hp = h0.hp ∧
    (w2n to_hp' - w2n h'.to_base) MOD 16 = 0 ∧
    h'.to_base <=+ to_hp' ∧
    to_hp <=+ to_hp' ∧
    (∀w2 v2. val_rel_in h0 (live_region h0 to_hp) w2 v2 ⇒
             val_rel_in h' (live_region h' to_hp') w2 v2) ∧
    LIST_REL (val_rel_in h' (live_region h' to_hp')) ws' vs ∧
    EVERY (λ(w, v). val_rel_in h' (live_region h' to_hp') w v) (ZIP (ws', vs))
Proof
  Induct_on ‘ws’
  >- (rpt gen_tac >> strip_tac >> gvs[s0_gc_copy_roots_def]) >>
  gen_tac >> rpt gen_tac >> strip_tac >>
  Cases_on ‘vs’ >> gvs[] >>
  qpat_x_assum ‘s0_gc_copy_roots to_hp h0 _ = _’ mp_tac >>
  simp[s0_gc_copy_roots_def] >>
  Cases_on ‘s0_gc_copy_root to_hp h0 h’ >> simp[] >>
  PairCases_on ‘x’ >> simp[] >>
  Cases_on ‘s0_gc_copy_roots x0 x1 ws’ >> simp[] >>
  PairCases_on ‘x’ >> simp[] >>
  strip_tac >> gvs[] >>
  mp_tac (SPECL [“to_hp:word64”, “h0:s0_heap”, “h:word64”,
                 “x0:word64”, “x1:s0_heap”, “x2:word64”, “h'':kl_val”]
    gc_copy_root_preserves_val_rel) >>
  simp[] >> strip_tac >>
  ‘LIST_REL (val_rel_in x1 (live_region x1 x0)) ws t’ by
    (fs[LIST_REL_EL_EQN]) >>
  first_x_assum (qspecl_then [‘t’, ‘x0’, ‘x1’, ‘to_hp'’, ‘h'’, ‘x2'’] mp_tac) >>
  simp[] >> strip_tac >>
  ‘to_hp <=+ to_hp'’ by (simp[WORD_LS] >> fs[WORD_LS] >> decide_tac) >>
  ‘∀w2 v2. val_rel_in h0 (live_region h0 to_hp) w2 v2 ⇒
           val_rel_in h' (live_region h' to_hp') w2 v2’ by
    (rpt strip_tac >> metis_tac[]) >>
  ‘val_rel_in h' (live_region h' to_hp') x2 h''’ by metis_tac[] >>
  simp[]
QED

val _ = export_theory ();
