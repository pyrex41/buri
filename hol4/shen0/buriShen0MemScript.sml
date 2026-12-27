(* Word-addressed heap state, alignment, bump allocation, and Cheney forwarding
   for Shen/0 (shen-jit v0.23). *)
open HolKernel Parse boolLib bossLib;
open wordsTheory blastLib optionTheory arithmeticTheory buriShen0ValueTheory;

val _ = new_theory "buriShen0Mem";

(* Word-addressed Shen/0 semispace heap state. *)
Datatype:
  s0_heap = <|
    mem : word64 -> word64;
    hp : word64;
    limit : word64;
    from_base : word64;
    from_end : word64;
    to_base : word64;
    to_end : word64
  |>
End

(* 8-byte alignment and non-wrapping 2-word (16-byte) pair region predicates. *)
Definition aligned8_def:
  aligned8 (p:word64) ⇔ (p && 7w) = 0w
End

Definition pair_no_wrap_def:
  pair_no_wrap (p:word64) ⇔ p <+ p + 16w
End

Definition in_from_def:
  in_from h p ⇔ h.from_base <=+ p ∧ p + 16w <=+ h.from_end ∧ pair_no_wrap p
End

Definition in_to_def:
  in_to h p ⇔ h.to_base <=+ p ∧ p + 16w <=+ h.to_end ∧ pair_no_wrap p
End

Definition spaces_disjoint_def:
  spaces_disjoint h ⇔
    h.from_base <=+ h.from_end ∧
    h.to_base <=+ h.to_end ∧
    (h.from_end <=+ h.to_base ∨ h.to_end <=+ h.from_base)
End

Definition heap_wf_def:
  heap_wf h ⇔
    aligned8 h.hp ∧
    h.from_base <=+ h.hp ∧
    h.hp <=+ h.limit ∧
    h.limit <=+ h.from_end ∧
    spaces_disjoint h
End

(* Primitive word read/write. *)
Definition s0_read_w_def:
  s0_read_w h (addr:word64) = h.mem addr
End

Definition s0_write_w_def:
  s0_write_w h (addr:word64) (v:word64) = h with mem := (addr =+ v) h.mem
End

(* 2-word aligned bump allocation for a cons cell [wa; wd]. *)
Definition s0_alloc_pair_def:
  s0_alloc_pair h wa wd =
    if aligned8 h.hp ∧ h.from_base <=+ h.hp ∧ h.hp + 16w <=+ h.limit ∧
       h.limit <=+ h.from_end ∧ pair_no_wrap h.hp
    then
      let p = h.hp in
      let m1 = (p =+ wa) h.mem in
      let m2 = ((p + 8w) =+ wd) m1 in
      SOME (h with <| mem := m2; hp := p + 16w |>, p || TAG_PAIR)
    else NONE
End

(* Overwrite a from-space object's first 2 words with [VM_FORWARD; dst || TAG_PAIR].
   Justified for every managed object (types 1..11) by buriShen0Value.words_ge_2. *)
Definition s0_write_forward_def:
  s0_write_forward h p dst =
    if aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧ spaces_disjoint h
    then
      let m1 = (p =+ VM_FORWARD) h.mem in
      let m2 = ((p + 8w) =+ (dst || TAG_PAIR)) m1 in
      SOME (h with mem := m2)
    else NONE
End

(* Copy a non-forwarded from-space pair at p to dst in to-space and forward p. *)
Definition s0_copy_pair_def:
  s0_copy_pair h p dst =
    if aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧
       spaces_disjoint h ∧ h.mem p ≠ VM_FORWARD
    then
      let wa = h.mem p in
      let wd = h.mem (p + 8w) in
      let m1 = (dst =+ wa) h.mem in
      let m2 = ((dst + 8w) =+ wd) m1 in
      let m3 = (p =+ VM_FORWARD) m2 in
      let m4 = ((p + 8w) =+ (dst || TAG_PAIR)) m3 in
      SOME (h with mem := m4)
    else NONE
End

(* --- Alignment, non-aliasing, and forwarding-size lemmas --- *)

Theorem aligned8_add_8:
  ∀p:word64. aligned8 p ⇒ aligned8 (p + 8w)
Proof
  simp[aligned8_def] >> BBLAST_TAC
QED

Theorem aligned8_add_16:
  ∀p:word64. aligned8 p ⇒ aligned8 (p + 16w)
Proof
  simp[aligned8_def] >> BBLAST_TAC
QED

Theorem aligned8_pair_ptr_tag:
  ∀p:word64.
    aligned8 p ⇒
    vtag (p || TAG_PAIR) = TAG_PAIR ∧
    vptr (p || TAG_PAIR) = p ∧
    vis_pointer (p || TAG_PAIR) ∧
    ¬vis_fix (p || TAG_PAIR)
Proof
  simp[aligned8_def, vtag_def, vptr_def, vis_pointer_def, vis_fix_def, TAG_PAIR_def] >>
  BBLAST_TAC
QED

Theorem pair_no_wrap_w2n:
  ∀p:word64. pair_no_wrap p ⇒ w2n p < 18446744073709551600
Proof
  gen_tac >> strip_tac >>
  ‘w2n p < 18446744073709551616’ by
    (mp_tac (INST_TYPE [alpha |-> “:64”] w2n_lt) >> simp[dimword_64]) >>
  CCONTR_TAC >>
  ‘(w2n p + 16) MOD 18446744073709551616 = w2n p - 18446744073709551600’ by
    (irule arithmeticTheory.MOD_UNIQUE >> qexists_tac ‘1n’ >> decide_tac) >>
  fs[pair_no_wrap_def, WORD_LO, word_add_def, w2n_n2w, dimword_64] >>
  decide_tac
QED

Theorem pair_no_wrap_w2n_add:
  ∀p:word64.
    pair_no_wrap p ⇒
    w2n p < 18446744073709551600 ∧
    w2n (p + 8w) = w2n p + 8 ∧
    w2n (p + 16w) = w2n p + 16
Proof
  gen_tac >> strip_tac >> drule pair_no_wrap_w2n >> strip_tac >>
  simp[word_add_def, w2n_n2w, dimword_64]
QED

Theorem pair_no_wrap_bounds:
  ∀p:word64. pair_no_wrap p ⇒ p ≠ p + 8w ∧ p <+ p + 8w ∧ p + 8w <+ p + 16w
Proof
  gen_tac >> strip_tac >> drule pair_no_wrap_w2n_add >> strip_tac >>
  rpt conj_tac
  >- (strip_tac >> ‘w2n p = w2n (p + 8w)’ by simp[] >> decide_tac)
  >- (simp[WORD_LO])
  >- (simp[WORD_LO])
QED

Theorem aligned8_mod_8:
  ∀p:word64. aligned8 p ⇔ w2n p MOD 8 = 0
Proof
  gen_tac >>
  mp_tac (SPECL [“3n”, “w2n (p:word64)”]
    (INST_TYPE [alpha |-> “:64”] wordsTheory.WORD_AND_EXP_SUB1)) >>
  REWRITE_TAC[n2w_w2n] >>
  CONV_TAC (LAND_CONV EVAL) >>
  simp[aligned8_def, w2n_eq_0, w2n_n2w, dimword_64] >>
  strip_tac >>
  ‘w2n p MOD 8 < 18446744073709551616’ by
    (‘w2n p MOD 8 < 8’ by simp[] >> decide_tac) >>
  simp[arithmeticTheory.LESS_MOD]
QED

Definition aligned16_def:
  aligned16 (p:word64) ⇔ (p && 15w) = 0w
End

Definition pairs_non_overlapping_def:
  pairs_non_overlapping (R:word64 -> bool) ⇔
    ∀p q. R p ∧ R q ∧ p ≠ q ⇒
      q ≠ p ∧ q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w
End

Theorem aligned16_imp_aligned8:
  ∀p:word64. aligned16 p ⇒ aligned8 p
Proof
  simp[aligned16_def, aligned8_def] >> BBLAST_TAC
QED

Theorem aligned16_mod_16:
  ∀p:word64. aligned16 p ⇔ w2n p MOD 16 = 0
Proof
  gen_tac >>
  mp_tac (SPECL [“4n”, “w2n (p:word64)”]
    (INST_TYPE [alpha |-> “:64”] wordsTheory.WORD_AND_EXP_SUB1)) >>
  REWRITE_TAC[n2w_w2n] >>
  CONV_TAC (LAND_CONV EVAL) >>
  simp[aligned16_def, w2n_eq_0, w2n_n2w, dimword_64] >>
  strip_tac >>
  ‘w2n p MOD 16 < 18446744073709551616’ by
    (‘w2n p MOD 16 < 16’ by simp[] >> decide_tac) >>
  simp[arithmeticTheory.LESS_MOD]
QED

Theorem non_overlapping_pair_disjoint:
  ∀p q:word64.
    pair_no_wrap p ∧ pair_no_wrap q ∧ (p + 16w <=+ q ∨ q + 16w <=+ p) ⇒
    q ≠ p ∧ q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w
Proof
  gen_tac >> gen_tac >> strip_tac >>
  imp_res_tac pair_no_wrap_w2n_add >>
  fs[WORD_LS] >>
  rpt conj_tac >>
  disch_then (ASSUME_TAC o AP_TERM “w2n:word64 -> num”) >>
  fs[] >> decide_tac
QED

Theorem aligned16_pair_disjoint:
  ∀p q:word64.
    aligned16 p ∧ aligned16 q ∧ pair_no_wrap p ∧ pair_no_wrap q ∧ p ≠ q ⇒
    q ≠ p ∧ q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w
Proof
  gen_tac >> gen_tac >> strip_tac >>
  imp_res_tac pair_no_wrap_w2n_add >>
  ‘w2n p MOD 16 = 0 ∧ w2n q MOD 16 = 0’ by fs[aligned16_mod_16] >>
  ‘w2n p = 16 * (w2n p DIV 16) ∧ w2n q = 16 * (w2n q DIV 16)’ by
    (mp_tac (MATCH_MP arithmeticTheory.DIVISION (DECIDE “0 < 16n”)) >>
     disch_then (fn th =>
       ASSUME_TAC (CONJUNCT1 (SPEC “w2n (p:word64)” th)) >>
       ASSUME_TAC (CONJUNCT1 (SPEC “w2n (q:word64)” th))) >>
     simp[arithmeticTheory.MULT_COMM]) >>
  ‘w2n p ≠ w2n q’ by metis_tac[w2n_11] >>
  ‘w2n p DIV 16 ≠ w2n q DIV 16’ by (strip_tac >> metis_tac[]) >>
  ‘w2n p + 16 ≤ w2n q ∨ w2n q + 16 ≤ w2n p’ by decide_tac >>
  ‘p + 16w <=+ q ∨ q + 16w <=+ p’ by simp[WORD_LS] >>
  irule non_overlapping_pair_disjoint >> simp[]
QED

Theorem from_to_pair_disjoint:
  ∀h p q.
    spaces_disjoint h ∧ in_from h p ∧ in_to h q ⇒
    q ≠ p ∧ q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w
Proof
  gen_tac >> gen_tac >> gen_tac >> strip_tac >>
  fs[spaces_disjoint_def, in_from_def, in_to_def, WORD_LS] >>
  imp_res_tac pair_no_wrap_w2n_add >>
  ‘w2n p + 16 ≤ w2n q ∨ w2n q + 16 ≤ w2n p’ by decide_tac >>
  mp_tac (SPECL [“p:word64”, “q:word64”] non_overlapping_pair_disjoint) >>
  simp[WORD_LS]
QED

(* Direct bridge to buriShen0Value.words_ge_2: every managed object has room
   for the 2-word forwarding record [VM_FORWARD; dst || TAG_PAIR]. *)
Theorem forward_fits_object:
  ∀t n:word64.
    1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒
    2w <=+ vwords (vheader t n)
Proof
  ACCEPT_TAC words_ge_2
QED

(* --- Allocation frame & alignment theorems --- *)

Theorem alloc_pair_aligned:
  ∀h wa wd h' w.
    s0_alloc_pair h wa wd = SOME (h', w) ⇒
    aligned8 h'.hp ∧
    vtag w = TAG_PAIR ∧
    vptr w = h.hp ∧
    w = h.hp || TAG_PAIR ∧
    h'.hp = h.hp + 16w ∧
    in_from h' h.hp
Proof
  rpt strip_tac >>
  qpat_x_assum ‘s0_alloc_pair _ _ _ = _’ mp_tac >>
  rw[s0_alloc_pair_def] >>
  gvs[in_from_def, aligned8_add_16, WORD_LS] >>
  TRY (metis_tac[aligned8_pair_ptr_tag, WORD_OR_COMM]) >>
  decide_tac
QED

Theorem alloc_pair_preserves_wf:
  ∀h wa wd h' w.
    heap_wf h ∧ s0_alloc_pair h wa wd = SOME (h', w) ⇒ heap_wf h'
Proof
  rpt strip_tac >>
  fs[heap_wf_def, s0_alloc_pair_def] >>
  Cases_on ‘aligned8 h.hp ∧ h.from_base <=+ h.hp ∧ h.hp + 16w <=+ h.limit ∧
            h.limit <=+ h.from_end ∧ pair_no_wrap h.hp’ >> fs[] >>
  gvs[spaces_disjoint_def, aligned8_add_16, WORD_LS] >>
  imp_res_tac pair_no_wrap_w2n_add >> decide_tac
QED

Theorem alloc_pair_reads:
  ∀h wa wd h' w.
    s0_alloc_pair h wa wd = SOME (h', w) ⇒
    h'.mem h.hp = wa ∧ h'.mem (h.hp + 8w) = wd
Proof
  rpt strip_tac >>
  fs[s0_alloc_pair_def] >>
  Cases_on ‘aligned8 h.hp ∧ h.from_base <=+ h.hp ∧ h.hp + 16w <=+ h.limit ∧
            h.limit <=+ h.from_end ∧ pair_no_wrap h.hp’ >> fs[] >>
  gvs[] >>
  drule pair_no_wrap_bounds >>
  simp[combinTheory.APPLY_UPDATE_THM]
QED

Theorem alloc_pair_preserves_other:
  ∀h wa wd h' w addr.
    s0_alloc_pair h wa wd = SOME (h', w) ∧ addr ≠ h.hp ∧ addr ≠ h.hp + 8w ⇒
    h'.mem addr = h.mem addr
Proof
  rpt strip_tac >>
  fs[s0_alloc_pair_def] >>
  Cases_on ‘aligned8 h.hp ∧ h.from_base <=+ h.hp ∧ h.hp + 16w <=+ h.limit ∧
            h.limit <=+ h.from_end ∧ pair_no_wrap h.hp’ >> fs[] >>
  gvs[combinTheory.APPLY_UPDATE_THM]
QED

Theorem alloc_pair_preserves_below:
  ∀h wa wd h' w addr.
    s0_alloc_pair h wa wd = SOME (h', w) ∧ addr <+ h.hp ⇒
    h'.mem addr = h.mem addr
Proof
  rpt strip_tac >>
  fs[s0_alloc_pair_def] >>
  Cases_on ‘aligned8 h.hp ∧ h.from_base <=+ h.hp ∧ h.hp + 16w <=+ h.limit ∧
            h.limit <=+ h.from_end ∧ pair_no_wrap h.hp’ >> fs[] >>
  gvs[] >>
  drule pair_no_wrap_w2n_add >> strip_tac >>
  ‘addr ≠ h.hp ∧ addr ≠ h.hp + 8w’ by
    (conj_tac >> disch_then (ASSUME_TAC o AP_TERM “w2n:word64 -> num”) >>
     fs[WORD_LO] >> decide_tac) >>
  simp[combinTheory.APPLY_UPDATE_THM]
QED

(* --- Forwarding frame theorems --- *)

Theorem forward_reads:
  ∀h p dst h'.
    s0_write_forward h p dst = SOME h' ⇒
    h'.mem p = VM_FORWARD ∧ h'.mem (p + 8w) = dst || TAG_PAIR
Proof
  rpt strip_tac >>
  fs[s0_write_forward_def] >>
  Cases_on ‘aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧ spaces_disjoint h’ >> fs[] >>
  gvs[in_from_def] >>
  drule pair_no_wrap_bounds >>
  simp[combinTheory.APPLY_UPDATE_THM]
QED

Theorem forward_preserves_other:
  ∀h p dst h' addr.
    s0_write_forward h p dst = SOME h' ∧ addr ≠ p ∧ addr ≠ p + 8w ⇒
    h'.mem addr = h.mem addr
Proof
  rpt strip_tac >>
  fs[s0_write_forward_def] >>
  Cases_on ‘aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧ spaces_disjoint h’ >> fs[] >>
  gvs[combinTheory.APPLY_UPDATE_THM]
QED

Theorem copy_pair_reads:
  ∀h p dst h'.
    s0_copy_pair h p dst = SOME h' ⇒
    h'.mem p = VM_FORWARD ∧
    h'.mem (p + 8w) = dst || TAG_PAIR ∧
    h'.mem dst = h.mem p ∧
    h'.mem (dst + 8w) = h.mem (p + 8w)
Proof
  rpt strip_tac >>
  fs[s0_copy_pair_def] >>
  Cases_on ‘aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧
            spaces_disjoint h ∧ h.mem p ≠ VM_FORWARD’ >> fs[] >>
  gvs[] >>
  drule_all from_to_pair_disjoint >> strip_tac >>
  ‘pair_no_wrap p ∧ pair_no_wrap dst’ by fs[in_from_def, in_to_def] >>
  imp_res_tac pair_no_wrap_bounds >>
  simp[combinTheory.APPLY_UPDATE_THM]
QED

Theorem copy_pair_preserves_other:
  ∀h p dst h' addr.
    s0_copy_pair h p dst = SOME h' ∧
    addr ≠ p ∧ addr ≠ p + 8w ∧ addr ≠ dst ∧ addr ≠ dst + 8w ⇒
    h'.mem addr = h.mem addr
Proof
  rpt strip_tac >>
  fs[s0_copy_pair_def] >>
  Cases_on ‘aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧
            spaces_disjoint h ∧ h.mem p ≠ VM_FORWARD’ >> fs[] >>
  gvs[combinTheory.APPLY_UPDATE_THM]
QED

val _ = export_theory ();
