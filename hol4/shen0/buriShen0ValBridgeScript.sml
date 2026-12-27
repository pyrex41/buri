(* Unified value refinement bridge connecting Shen/0's pure heap value subset
   (buriShen0Heap$kl_val) directly to Buri's full KLambda value datatype
   (buriKLValue$value).

   Note: `buriShen0Heap$kl_val` currently has exactly four constructors:
     VNum (NInt int), VBool bool, VNil, VCons kl_val kl_val.
   (It does not contain VEmpty or VSym; VNil is the empty-list constructor in
   both buriShen0Heap$kl_val and buriKLValue$value.) Every constructor embeds
   totally and injectively into buriKLValue$value. *)
open HolKernel Parse boolLib bossLib;
open wordsTheory integerTheory listTheory optionTheory arithmeticTheory
     buriKLSyntaxTheory buriKLValueTheory
     buriShen0ValueTheory buriShen0MemTheory buriShen0HeapTheory;

val _ = new_theory "buriShen0ValBridge";

(* Total embedding of Shen/0 numeric payloads into buriKLSyntax$kl_number. *)
Definition s0_kl_num_to_buri_def:
  s0_kl_num_to_buri (buriShen0Heap$NInt i) = buriKLSyntax$NInt i
End

(* Total injective embedding of buriShen0Heap$kl_val into buriKLValue$value. *)
Definition s0_kl_to_buri_def:
  s0_kl_to_buri (buriShen0Heap$VNum (buriShen0Heap$NInt i)) =
    buriKLValue$VNum (buriKLSyntax$NInt i) ∧
  s0_kl_to_buri (buriShen0Heap$VBool b) =
    buriKLValue$VBool b ∧
  s0_kl_to_buri buriShen0Heap$VNil =
    buriKLValue$VNil ∧
  s0_kl_to_buri (buriShen0Heap$VCons h t) =
    buriKLValue$VCons (s0_kl_to_buri h) (s0_kl_to_buri t)
End

(* Unified region-parameterized and top-level refinement relations over
   buriKLValue$value. *)
Definition buri_val_rel_in_def:
  buri_val_rel_in (h:s0_heap) R (w:word64) (v:buriKLValue$value) ⇔
    ∃kv:buriShen0Heap$kl_val. val_rel_in h R w kv ∧ s0_kl_to_buri kv = v
End

Definition buri_val_rel_def:
  buri_val_rel (h:s0_heap) (w:word64) (v:buriKLValue$value) ⇔
    ∃kv:buriShen0Heap$kl_val. val_rel h w kv ∧ s0_kl_to_buri kv = v
End

(* --- Embedding injectivity and basic properties --- *)

Theorem s0_kl_num_to_buri_11:
  ∀n1 n2:buriShen0Heap$kl_num.
    s0_kl_num_to_buri n1 = s0_kl_num_to_buri n2 ⇔ n1 = n2
Proof
  Cases >> Cases >> simp[s0_kl_num_to_buri_def]
QED

Theorem s0_kl_to_buri_VNum:
  ∀n:buriShen0Heap$kl_num.
    s0_kl_to_buri (buriShen0Heap$VNum n) = buriKLValue$VNum (s0_kl_num_to_buri n)
Proof
  Cases >> simp[s0_kl_to_buri_def, s0_kl_num_to_buri_def]
QED

Theorem s0_kl_to_buri_11:
  ∀k1 k2:buriShen0Heap$kl_val.
    s0_kl_to_buri k1 = s0_kl_to_buri k2 ⇔ k1 = k2
Proof
  Induct_on ‘k1’ >> Cases_on ‘k2’ >>
  simp[s0_kl_to_buri_VNum, s0_kl_to_buri_def, s0_kl_num_to_buri_11]
QED

Theorem s0_kl_to_buri_vok:
  ∀(kv:buriShen0Heap$kl_val) (n:num). buriKLValue$vok n (s0_kl_to_buri kv)
Proof
  Induct
  >- (Cases >> simp[s0_kl_to_buri_def, buriKLValueTheory.vok_rules])
  >- simp[s0_kl_to_buri_def, buriKLValueTheory.vok_rules]
  >- simp[s0_kl_to_buri_def, buriKLValueTheory.vok_rules]
  >- simp[s0_kl_to_buri_def, buriKLValueTheory.vok_rules]
QED

Theorem buri_val_rel_eq_in:
  ∀h w v. buri_val_rel h w v ⇔ buri_val_rel_in h (heap_region h) w v
Proof
  simp[buri_val_rel_def, buri_val_rel_in_def, val_rel_def]
QED

Theorem buri_val_rel_in_intro:
  ∀h R w kv. val_rel_in h R w kv ⇒ buri_val_rel_in h R w (s0_kl_to_buri kv)
Proof
  rpt strip_tac >> simp[buri_val_rel_in_def] >> qexists_tac ‘kv’ >> simp[]
QED

Theorem buri_val_rel_intro:
  ∀h w kv. val_rel h w kv ⇒ buri_val_rel h w (s0_kl_to_buri kv)
Proof
  rpt strip_tac >> simp[buri_val_rel_def] >> qexists_tac ‘kv’ >> simp[]
QED

Theorem buri_val_rel_in_embed_iff:
  ∀h R w kv. buri_val_rel_in h R w (s0_kl_to_buri kv) ⇔ val_rel_in h R w kv
Proof
  simp[buri_val_rel_in_def, s0_kl_to_buri_11]
QED

Theorem buri_val_rel_embed_iff:
  ∀h w kv. buri_val_rel h w (s0_kl_to_buri kv) ⇔ val_rel h w kv
Proof
  simp[buri_val_rel_def, s0_kl_to_buri_11]
QED

Theorem buri_val_rel_in_not_forward:
  ∀h R w v. buri_val_rel_in h R w v ⇒ w ≠ VM_FORWARD
Proof
  rw[buri_val_rel_in_def] >> metis_tac[val_rel_in_not_forward]
QED

Theorem buri_val_rel_not_forward:
  ∀h w v. buri_val_rel h w v ⇒ w ≠ VM_FORWARD
Proof
  rw[buri_val_rel_def, val_rel_def] >> metis_tac[val_rel_in_not_forward]
QED

(* --- Constructor characterizations (fixnum, bool, nil, cons, forward) --- *)

Theorem buri_val_rel_in_fixnum:
  ∀h R n.
    fix_fits n ⇒
    buri_val_rel_in h R (vfix n) (buriKLValue$VNum (buriKLSyntax$NInt (w2i n)))
Proof
  rpt strip_tac >> simp[buri_val_rel_in_def] >>
  qexists_tac ‘buriShen0Heap$VNum (buriShen0Heap$NInt (w2i n))’ >>
  simp[s0_kl_to_buri_def, val_rel_in_fixnum]
QED

Theorem buri_val_rel_fixnum:
  ∀h n.
    fix_fits n ⇒
    buri_val_rel h (vfix n) (buriKLValue$VNum (buriKLSyntax$NInt (w2i n)))
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_fixnum]
QED

Theorem buri_val_rel_in_fix_inv:
  ∀h R n v.
    fix_fits n ⇒
    (buri_val_rel_in h R (vfix n) v ⇔
       v = buriKLValue$VNum (buriKLSyntax$NInt (w2i n)))
Proof
  rw[buri_val_rel_in_def, val_rel_in_fix_inv, s0_kl_to_buri_def] >> eq_tac >> rw[]
QED

Theorem buri_val_rel_fix_inv:
  ∀h n v.
    fix_fits n ⇒
    (buri_val_rel h (vfix n) v ⇔
       v = buriKLValue$VNum (buriKLSyntax$NInt (w2i n)))
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_fix_inv]
QED

Theorem buri_val_rel_in_nil:
  ∀h R. buri_val_rel_in h R VM_NIL buriKLValue$VNil
Proof
  rpt strip_tac >> simp[buri_val_rel_in_def] >>
  qexists_tac ‘buriShen0Heap$VNil’ >> simp[s0_kl_to_buri_def, val_rel_in_rules]
QED

Theorem buri_val_rel_nil:
  ∀h. buri_val_rel h VM_NIL buriKLValue$VNil
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_nil]
QED

Theorem buri_val_rel_in_nil_inv:
  ∀h R v. buri_val_rel_in h R VM_NIL v ⇔ v = buriKLValue$VNil
Proof
  rw[buri_val_rel_in_def, val_rel_in_nil_inv, s0_kl_to_buri_def] >> eq_tac >> rw[]
QED

Theorem buri_val_rel_nil_inv:
  ∀h v. buri_val_rel h VM_NIL v ⇔ v = buriKLValue$VNil
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_nil_inv]
QED

Theorem buri_val_rel_in_true:
  ∀h R. buri_val_rel_in h R VM_TRUE (buriKLValue$VBool T)
Proof
  rpt strip_tac >> simp[buri_val_rel_in_def] >>
  qexists_tac ‘buriShen0Heap$VBool T’ >> simp[s0_kl_to_buri_def, val_rel_in_rules]
QED

Theorem buri_val_rel_true:
  ∀h. buri_val_rel h VM_TRUE (buriKLValue$VBool T)
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_true]
QED

Theorem buri_val_rel_in_true_inv:
  ∀h R v. buri_val_rel_in h R VM_TRUE v ⇔ v = buriKLValue$VBool T
Proof
  rw[buri_val_rel_in_def, val_rel_in_true_inv, s0_kl_to_buri_def] >> eq_tac >> rw[]
QED

Theorem buri_val_rel_true_inv:
  ∀h v. buri_val_rel h VM_TRUE v ⇔ v = buriKLValue$VBool T
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_true_inv]
QED

Theorem buri_val_rel_in_false:
  ∀h R. buri_val_rel_in h R VM_FALSE (buriKLValue$VBool F)
Proof
  rpt strip_tac >> simp[buri_val_rel_in_def] >>
  qexists_tac ‘buriShen0Heap$VBool F’ >> simp[s0_kl_to_buri_def, val_rel_in_rules]
QED

Theorem buri_val_rel_false:
  ∀h. buri_val_rel h VM_FALSE (buriKLValue$VBool F)
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_false]
QED

Theorem buri_val_rel_in_false_inv:
  ∀h R v. buri_val_rel_in h R VM_FALSE v ⇔ v = buriKLValue$VBool F
Proof
  rw[buri_val_rel_in_def, val_rel_in_false_inv, s0_kl_to_buri_def] >> eq_tac >> rw[]
QED

Theorem buri_val_rel_false_inv:
  ∀h v. buri_val_rel h VM_FALSE v ⇔ v = buriKLValue$VBool F
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_false_inv]
QED

Theorem buri_val_rel_in_bool_inv:
  ∀h R b v.
    buri_val_rel_in h R (if b then VM_TRUE else VM_FALSE) v ⇔
      v = buriKLValue$VBool b
Proof
  Cases_on ‘b’ >> simp[buri_val_rel_in_true_inv, buri_val_rel_in_false_inv]
QED

Theorem buri_val_rel_bool_inv:
  ∀h b v.
    buri_val_rel h (if b then VM_TRUE else VM_FALSE) v ⇔
      v = buriKLValue$VBool b
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_bool_inv]
QED

Theorem buri_val_rel_in_cons_intro:
  ∀h R p wa wd va vd.
    aligned8 p ∧ pair_no_wrap p ∧ R p ∧
    h.mem p ≠ VM_FORWARD ∧
    h.mem p = wa ∧ h.mem (p + 8w) = wd ∧
    buri_val_rel_in h R wa va ∧ buri_val_rel_in h R wd vd ⇒
    buri_val_rel_in h R (p || TAG_PAIR) (buriKLValue$VCons va vd)
Proof
  rw[buri_val_rel_in_def] >>
  qexists_tac ‘buriShen0Heap$VCons kv kv'’ >>
  simp[s0_kl_to_buri_def] >>
  irule (cj 5 val_rel_in_rules) >> simp[] >> metis_tac[]
QED

Theorem buri_val_rel_cons_intro:
  ∀h p wa wd va vd.
    aligned8 p ∧ pair_no_wrap p ∧ heap_region h p ∧
    h.mem p ≠ VM_FORWARD ∧
    h.mem p = wa ∧ h.mem (p + 8w) = wd ∧
    buri_val_rel h wa va ∧ buri_val_rel h wd vd ⇒
    buri_val_rel h (p || TAG_PAIR) (buriKLValue$VCons va vd)
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_cons_intro]
QED

Theorem buri_val_rel_in_pair_read_inv:
  ∀h R p v.
    aligned8 p ∧ pair_no_wrap p ∧ h.mem p ≠ VM_FORWARD ∧
    buri_val_rel_in h R (p || TAG_PAIR) v ⇒
    ∃va vd.
      v = buriKLValue$VCons va vd ∧
      R p ∧
      buri_val_rel_in h R (h.mem p) va ∧
      buri_val_rel_in h R (h.mem (p + 8w)) vd
Proof
  rw[buri_val_rel_in_def] >>
  drule_all val_rel_in_pair_read_inv >> strip_tac >>
  gvs[s0_kl_to_buri_def] >> metis_tac[]
QED

Theorem buri_val_rel_pair_read_inv:
  ∀h p v.
    aligned8 p ∧ pair_no_wrap p ∧ h.mem p ≠ VM_FORWARD ∧
    buri_val_rel h (p || TAG_PAIR) v ⇒
    ∃va vd.
      v = buriKLValue$VCons va vd ∧
      heap_region h p ∧
      buri_val_rel h (h.mem p) va ∧
      buri_val_rel h (h.mem (p + 8w)) vd
Proof
  simp[buri_val_rel_eq_in, buri_val_rel_in_pair_read_inv]
QED

Theorem buri_val_rel_in_pair_fwd_inv:
  ∀h R p v.
    aligned8 p ∧ pair_no_wrap p ∧ h.mem p = VM_FORWARD ∧
    buri_val_rel_in h R (p || TAG_PAIR) v ⇒
    R p ∧ buri_val_rel_in h R (h.mem (p + 8w)) v
Proof
  rw[buri_val_rel_in_def] >>
  drule_all val_rel_in_pair_fwd_inv >> strip_tac >>
  metis_tac[]
QED

Theorem buri_val_rel_pair_fwd_inv:
  ∀h p v.
    aligned8 p ∧ pair_no_wrap p ∧ h.mem p = VM_FORWARD ∧
    buri_val_rel h (p || TAG_PAIR) v ⇒
    heap_region h p ∧ buri_val_rel h (h.mem (p + 8w)) v
Proof
  simp[buri_val_rel_eq_in] >> metis_tac[buri_val_rel_in_pair_fwd_inv]
QED

Theorem buri_val_rel_in_eq_scalar:
  ∀h R w1 w2 v1 v2.
    is_scalar_word w1 ∧ is_scalar_word w2 ∧
    buri_val_rel_in h R w1 v1 ∧ buri_val_rel_in h R w2 v2 ⇒
    ((w1 = w2) ⇔ (v1 = v2))
Proof
  rw[buri_val_rel_in_def] >>
  simp[s0_kl_to_buri_11] >>
  metis_tac[val_rel_in_eq_scalar]
QED

Theorem buri_val_rel_eq_scalar:
  ∀h w1 w2 v1 v2.
    is_scalar_word w1 ∧ is_scalar_word w2 ∧
    buri_val_rel h w1 v1 ∧ buri_val_rel h w2 v2 ⇒
    ((w1 = w2) ⇔ (v1 = v2))
Proof
  simp[buri_val_rel_eq_in] >> metis_tac[buri_val_rel_in_eq_scalar]
QED

(* --- Monotonicity & forwarding-extension transfer --- *)

Theorem buri_val_rel_in_mono:
  ∀h R1 w v h' R2.
    buri_val_rel_in h R1 w v ∧
    (∀q. R1 q ⇒ R2 q) ∧
    (∀q. R1 q ∧ aligned8 q ∧ pair_no_wrap q ⇒
         h'.mem q = h.mem q ∧ h'.mem (q + 8w) = h.mem (q + 8w)) ⇒
    buri_val_rel_in h' R2 w v
Proof
  rw[buri_val_rel_in_def] >> qexists_tac ‘kv’ >> simp[] >>
  drule val_rel_in_mono >> disch_then irule >> simp[]
QED

Theorem buri_val_rel_in_fwd_ext:
  ∀h R1 w v h' R2.
    buri_val_rel_in h R1 w v ∧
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
    buri_val_rel_in h' R2 w v
Proof
  rw[buri_val_rel_in_def] >> qexists_tac ‘kv’ >> simp[] >>
  drule val_rel_in_fwd_ext >>
  disch_then (qspecl_then [‘h'’, ‘R2’] irule) >>
  metis_tac[]
QED

(* --- Preservation under s0_alloc_pair --- *)

Theorem alloc_pair_preserves_buri_val_rel_in:
  ∀h to_hp wa wd h' wnew va vd.
    spaces_disjoint h ∧
    (w2n h.hp - w2n h.from_base) MOD 16 = 0 ∧
    s0_alloc_pair h wa wd = SOME (h', wnew) ∧
    buri_val_rel_in h (live_region h to_hp) wa va ∧
    buri_val_rel_in h (live_region h to_hp) wd vd ⇒
    (∀w v. buri_val_rel_in h (live_region h to_hp) w v ⇒
           buri_val_rel_in h' (live_region h' to_hp) w v) ∧
    buri_val_rel_in h' (live_region h' to_hp) wnew (buriKLValue$VCons va vd)
Proof
  rw[buri_val_rel_in_def] >>
  mp_tac (SPECL [“h:s0_heap”, “to_hp:word64”, “wa:word64”, “wd:word64”,
                 “h':s0_heap”, “wnew:word64”, “kv:buriShen0Heap$kl_val”,
                 “kv':buriShen0Heap$kl_val”] alloc_pair_preserves_val_rel_in) >>
  simp[] >> strip_tac
  >- metis_tac[]
  >- (qexists_tac ‘buriShen0Heap$VCons kv kv'’ >> simp[s0_kl_to_buri_def])
QED

Theorem alloc_pair_preserves_buri_val_rel:
  ∀h wa wd h' wnew va vd.
    spaces_disjoint h ∧
    s0_alloc_pair h wa wd = SOME (h', wnew) ∧
    buri_val_rel h wa va ∧
    buri_val_rel h wd vd ⇒
    (∀w v. buri_val_rel h w v ⇒ buri_val_rel h' w v) ∧
    buri_val_rel h' wnew (buriKLValue$VCons va vd)
Proof
  rw[buri_val_rel_def] >>
  mp_tac (SPECL [“h:s0_heap”, “wa:word64”, “wd:word64”,
                 “h':s0_heap”, “wnew:word64”, “kv:buriShen0Heap$kl_val”,
                 “kv':buriShen0Heap$kl_val”] alloc_pair_preserves_val_rel) >>
  simp[] >> strip_tac
  >- metis_tac[]
  >- (qexists_tac ‘buriShen0Heap$VCons kv kv'’ >> simp[s0_kl_to_buri_def])
QED

(* --- Preservation under s0_write_forward and s0_copy_pair --- *)

Theorem s0_write_forward_inv:
  ∀h p dst h'.
    s0_write_forward h p dst = SOME h' ⇒
    h'.from_base = h.from_base ∧ h'.from_end = h.from_end ∧
    h'.to_base = h.to_base ∧ h'.to_end = h.to_end ∧ h'.hp = h.hp ∧
    aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧
    spaces_disjoint h
Proof
  rpt strip_tac >>
  qpat_x_assum ‘s0_write_forward _ _ _ = _’ mp_tac >>
  simp[s0_write_forward_def] >>
  Cases_on ‘aligned8 p ∧ aligned8 dst ∧ in_from h p ∧ in_to h dst ∧ spaces_disjoint h’ >>
  simp[] >> strip_tac >> gvs[]
QED

Theorem write_forward_preserves_buri_val_rel_in:
  ∀h to_hp to_hp' p dst h'.
    (w2n p - w2n h.from_base) MOD 16 = 0 ∧
    p + 16w <=+ h.hp ∧
    (w2n dst - w2n h.to_base) MOD 16 = 0 ∧
    dst + 16w <=+ to_hp' ∧
    to_hp <=+ to_hp' ∧
    h.mem p ≠ VM_FORWARD ∧
    h.mem dst = h.mem p ∧
    h.mem (dst + 8w) = h.mem (p + 8w) ∧
    s0_write_forward h p dst = SOME h' ⇒
    (∀w v. buri_val_rel_in h (live_region h to_hp) w v ⇒
           buri_val_rel_in h' (live_region h' to_hp') w v) ∧
    (∀v. buri_val_rel_in h (live_region h to_hp) (p || TAG_PAIR) v ⇒
         buri_val_rel_in h' (live_region h' to_hp') (dst || TAG_PAIR) v ∧
         buri_val_rel_in h' (live_region h' to_hp') (p || TAG_PAIR) v)
Proof
  gen_tac >> gen_tac >> gen_tac >> gen_tac >> gen_tac >> gen_tac >> strip_tac >>
  imp_res_tac s0_write_forward_inv >>
  ‘pair_no_wrap p ∧ pair_no_wrap dst’ by fs[in_from_def, in_to_def] >>
  imp_res_tac forward_reads >>
  drule_all from_to_pair_disjoint >> strip_tac >>
  ‘h'.mem dst = h.mem p ∧ h'.mem (dst + 8w) = h.mem (p + 8w)’ by
    metis_tac[forward_preserves_other] >>
  ‘∀q. live_region h to_hp q ⇒ live_region h' to_hp' q’ by
    (gen_tac >> simp[live_region_def] >> strip_tac
     >- (DISJ1_TAC >> fs[in_from_def])
     >- (DISJ2_TAC >> fs[in_to_def] >> fs[WORD_LS] >> decide_tac)) >>
  ‘live_region h' to_hp' dst’ by
    (simp[live_region_def, in_to_def] >> fs[in_to_def]) >>
  ‘∀q. live_region h to_hp q ∧ q ≠ p ⇒
       q ≠ p ∧ q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w’ by
    (gen_tac >> strip_tac >>
     drule live_region_non_overlapping >>
     simp[pairs_non_overlapping_def] >> strip_tac >>
     ‘live_region h to_hp p’ by simp[live_region_def] >>
     metis_tac[]) >>
  ‘∀w v. buri_val_rel_in h (live_region h to_hp) w v ⇒
         buri_val_rel_in h' (live_region h' to_hp') w v’ by
    (rpt strip_tac >>
     drule buri_val_rel_in_fwd_ext >>
     disch_then (qspecl_then [‘h'’, ‘live_region h' to_hp'’] irule) >>
     rpt strip_tac
     >- (Cases_on ‘q = p’
         >- (DISJ2_TAC >> qexists_tac ‘dst’ >> gvs[])
         >- (DISJ1_TAC >>
             ‘q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w’ by
               (qpat_assum ‘∀q. live_region h to_hp q ∧ q ≠ p ⇒ _’ (qspec_then ‘q’ mp_tac) >> simp[]) >>
             conj_tac >>
             (mp_tac (SPECL [“h:s0_heap”, “p:word64”, “dst:word64”, “h':s0_heap”] (GEN_ALL forward_preserves_other)) >>
              simp[])))
     >- (‘q ≠ p’ by (strip_tac >> gvs[]) >>
         ‘q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w’ by
           (qpat_assum ‘∀q. live_region h to_hp q ∧ q ≠ p ⇒ _’ (qspec_then ‘q’ mp_tac) >> simp[]) >>
         mp_tac (SPECL [“h:s0_heap”, “p:word64”, “dst:word64”, “h':s0_heap”] (GEN_ALL forward_preserves_other)) >>
         simp[])
     >- (‘q ≠ p’ by (strip_tac >> gvs[]) >>
         ‘q ≠ p + 8w ∧ q + 8w ≠ p ∧ q + 8w ≠ p + 8w’ by
           (qpat_assum ‘∀q. live_region h to_hp q ∧ q ≠ p ⇒ _’ (qspec_then ‘q’ mp_tac) >> simp[]) >>
         mp_tac (SPECL [“h:s0_heap”, “p:word64”, “dst:word64”, “h':s0_heap”] (GEN_ALL forward_preserves_other)) >>
         simp[])
     >- (first_x_assum irule >> first_assum ACCEPT_TAC)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> strip_tac >>
  ‘buri_val_rel_in h' (live_region h' to_hp') (p || TAG_PAIR) v’ by
    (first_assum irule >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (SPECL [“h':s0_heap”, “live_region h' to_hp'”, “p:word64”, “v:buriKLValue$value”]
        buri_val_rel_in_pair_fwd_inv) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >>
      qpat_x_assum ‘buri_val_rel_in h' (live_region h' to_hp') (h'.mem (p + 8w)) v’ mp_tac >>
      simp[])
  >- first_assum ACCEPT_TAC
QED

Theorem write_forward_preserves_buri_val_rel:
  ∀h to_hp p dst h'.
    (w2n p - w2n h.from_base) MOD 16 = 0 ∧
    p + 16w <=+ h.hp ∧
    (w2n dst - w2n h.to_base) MOD 16 = 0 ∧
    h.mem p ≠ VM_FORWARD ∧
    h.mem dst = h.mem p ∧
    h.mem (dst + 8w) = h.mem (p + 8w) ∧
    s0_write_forward h p dst = SOME h' ⇒
    (∀w v. buri_val_rel_in h (live_region h to_hp) w v ⇒ buri_val_rel h' w v) ∧
    (∀v. buri_val_rel_in h (live_region h to_hp) (p || TAG_PAIR) v ⇒
         buri_val_rel h' (dst || TAG_PAIR) v ∧ buri_val_rel h' (p || TAG_PAIR) v)
Proof
  gen_tac >> gen_tac >> gen_tac >> gen_tac >> gen_tac >> strip_tac >>
  imp_res_tac s0_write_forward_inv >>
  Cases_on ‘to_hp <=+ h.to_end’
  >- (mp_tac (SPECL [“h:s0_heap”, “to_hp:word64”, “h.to_end”,
                     “p:word64”, “dst:word64”, “h':s0_heap”]
        write_forward_preserves_buri_val_rel_in) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[in_to_def]) >>
      strip_tac >>
      ‘∀q. live_region h' h.to_end q ⇒ heap_region h' q’ by
        (gen_tac >> simp[live_region_def, heap_region_def] >> strip_tac >> simp[]) >>
      ‘∀w v. buri_val_rel_in h' (live_region h' h.to_end) w v ⇒ buri_val_rel h' w v’ by
        (rpt strip_tac >> simp[buri_val_rel_eq_in] >>
         drule buri_val_rel_in_mono >>
         disch_then (qspecl_then [‘h'’, ‘heap_region h'’] irule) >> simp[]) >>
      metis_tac[])
  >- (mp_tac (SPECL [“h:s0_heap”, “to_hp:word64”, “to_hp:word64”,
                     “p:word64”, “dst:word64”, “h':s0_heap”]
        write_forward_preserves_buri_val_rel_in) >>
      impl_tac >-
        (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         fs[in_to_def, WORD_LS] >> decide_tac) >>
      strip_tac >>
      ‘∀q. live_region h' to_hp q ⇒ heap_region h' q’ by
        (gen_tac >> simp[live_region_def, heap_region_def] >> strip_tac >> simp[]) >>
      ‘∀w v. buri_val_rel_in h' (live_region h' to_hp) w v ⇒ buri_val_rel h' w v’ by
        (rpt strip_tac >> simp[buri_val_rel_eq_in] >>
         drule buri_val_rel_in_mono >>
         disch_then (qspecl_then [‘h'’, ‘heap_region h'’] irule) >> simp[]) >>
      metis_tac[])
QED

Theorem forward_pair_preserves_buri_val_rel_in:
  ∀h to_hp p h'.
    (w2n to_hp - w2n h.to_base) MOD 16 = 0 ∧
    (w2n p - w2n h.from_base) MOD 16 = 0 ∧
    p + 16w <=+ h.hp ∧
    s0_copy_pair h p to_hp = SOME h' ⇒
    (∀w v. buri_val_rel_in h (live_region h to_hp) w v ⇒
           buri_val_rel_in h' (live_region h' (to_hp + 16w)) w v) ∧
    (∀v. buri_val_rel_in h (live_region h to_hp) (p || TAG_PAIR) v ⇒
         buri_val_rel_in h' (live_region h' (to_hp + 16w)) (to_hp || TAG_PAIR) v ∧
         buri_val_rel_in h' (live_region h' (to_hp + 16w)) (p || TAG_PAIR) v)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all forward_pair_preserves_val_rel_in >> strip_tac >>
  rw[buri_val_rel_in_def] >> metis_tac[]
QED

Theorem forward_pair_preserves_buri_val_rel:
  ∀h dst p h'.
    (w2n dst - w2n h.to_base) MOD 16 = 0 ∧
    (w2n p - w2n h.from_base) MOD 16 = 0 ∧
    p + 16w <=+ h.hp ∧
    s0_copy_pair h p dst = SOME h' ⇒
    (∀w v. buri_val_rel_in h (live_region h dst) w v ⇒ buri_val_rel h' w v) ∧
    (∀v. buri_val_rel_in h (live_region h dst) (p || TAG_PAIR) v ⇒
         buri_val_rel h' (dst || TAG_PAIR) v ∧ buri_val_rel h' (p || TAG_PAIR) v)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all forward_pair_preserves_val_rel >> strip_tac >>
  rw[buri_val_rel_in_def, buri_val_rel_def] >> metis_tac[]
QED

(* --- Preservation under s0_gc_copy_root and s0_gc_copy_roots --- *)

Theorem gc_copy_root_preserves_buri_val_rel:
  ∀to_hp h w to_hp' h' w' v.
    spaces_disjoint h ∧
    (w2n to_hp - w2n h.to_base) MOD 16 = 0 ∧
    h.to_base <=+ to_hp ∧
    s0_gc_copy_root to_hp h w = SOME (to_hp', h', w') ∧
    buri_val_rel_in h (live_region h to_hp) w v ⇒
    spaces_disjoint h' ∧
    h'.from_base = h.from_base ∧ h'.from_end = h.from_end ∧
    h'.to_base = h.to_base ∧ h'.to_end = h.to_end ∧ h'.hp = h.hp ∧
    (w2n to_hp' - w2n h'.to_base) MOD 16 = 0 ∧
    h'.to_base <=+ to_hp' ∧
    to_hp <=+ to_hp' ∧
    (∀w2 v2. buri_val_rel_in h (live_region h to_hp) w2 v2 ⇒
             buri_val_rel_in h' (live_region h' to_hp') w2 v2) ∧
    buri_val_rel_in h' (live_region h' to_hp') w' v
Proof
  rw[buri_val_rel_in_def] >>
  mp_tac (SPECL [“to_hp:word64”, “h:s0_heap”, “w:word64”,
                 “to_hp':word64”, “h':s0_heap”, “w':word64”,
                 “kv:buriShen0Heap$kl_val”] gc_copy_root_preserves_val_rel) >>
  simp[] >> strip_tac >> simp[] >> metis_tac[]
QED

Theorem gc_copy_roots_preserves_buri_val_rel:
  ∀ws vs to_hp h0 to_hp' h' ws'.
    spaces_disjoint h0 ∧
    (w2n to_hp - w2n h0.to_base) MOD 16 = 0 ∧
    h0.to_base <=+ to_hp ∧
    s0_gc_copy_roots to_hp h0 ws = SOME (to_hp', h', ws') ∧
    LIST_REL (buri_val_rel_in h0 (live_region h0 to_hp)) ws vs ⇒
    spaces_disjoint h' ∧
    h'.from_base = h0.from_base ∧ h'.from_end = h0.from_end ∧
    h'.to_base = h0.to_base ∧ h'.to_end = h0.to_end ∧ h'.hp = h0.hp ∧
    (w2n to_hp' - w2n h'.to_base) MOD 16 = 0 ∧
    h'.to_base <=+ to_hp' ∧
    to_hp <=+ to_hp' ∧
    (∀w2 v2. buri_val_rel_in h0 (live_region h0 to_hp) w2 v2 ⇒
             buri_val_rel_in h' (live_region h' to_hp') w2 v2) ∧
    LIST_REL (buri_val_rel_in h' (live_region h' to_hp')) ws' vs ∧
    EVERY (λ(w, v). buri_val_rel_in h' (live_region h' to_hp') w v) (ZIP (ws', vs))
Proof
  rpt strip_tac >>
  ‘∃kvs. LIST_REL (val_rel_in h0 (live_region h0 to_hp)) ws kvs ∧ vs = MAP s0_kl_to_buri kvs’ by
    (irule (Q.prove(
       ‘∀h R ws vs.
          LIST_REL (buri_val_rel_in h R) ws vs ⇒
          ∃kvs. LIST_REL (val_rel_in h R) ws kvs ∧ vs = MAP s0_kl_to_buri kvs’,
       ntac 2 gen_tac >> Induct_on ‘ws’ >> rpt strip_tac >> gvs[] >>
       fs[buri_val_rel_in_def] >>
       last_x_assum drule >> strip_tac >>
       qexists_tac ‘kv::kvs’ >> simp[])) >>
     first_assum ACCEPT_TAC) >>
  gvs[] >>
  mp_tac (SPECL [“ws:word64 list”, “kvs:buriShen0Heap$kl_val list”,
                 “to_hp:word64”, “h0:s0_heap”,
                 “to_hp':word64”, “h':s0_heap”, “ws':word64 list”]
    gc_copy_roots_preserves_val_rel) >>
  simp[] >> strip_tac >>
  ‘∀w2 v2. buri_val_rel_in h0 (live_region h0 to_hp) w2 v2 ⇒
           buri_val_rel_in h' (live_region h' to_hp') w2 v2’ by
    (rw[buri_val_rel_in_def] >> qexists_tac ‘kv’ >> simp[]) >>
  ‘LIST_REL (buri_val_rel_in h' (live_region h' to_hp')) ws' (MAP s0_kl_to_buri kvs)’ by
    (qpat_x_assum ‘LIST_REL (val_rel_in h' (live_region h' to_hp')) ws' kvs’ mp_tac >>
     MAP_EVERY qid_spec_tac [‘kvs’, ‘ws'’] >>
     Induct >> rpt strip_tac >> gvs[buri_val_rel_in_def] >> metis_tac[]) >>
  ‘EVERY (λ(w, v). buri_val_rel_in h' (live_region h' to_hp') w v)
         (ZIP (ws', MAP s0_kl_to_buri kvs))’ by
    (qpat_x_assum ‘LIST_REL (val_rel_in h' (live_region h' to_hp')) ws' kvs’ mp_tac >>
     MAP_EVERY qid_spec_tac [‘kvs’, ‘ws'’] >>
     Induct >> rpt strip_tac >> gvs[buri_val_rel_in_def] >> metis_tac[]) >>
  simp[]
QED

val _ = export_theory ();
