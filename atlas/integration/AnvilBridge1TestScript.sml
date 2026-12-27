open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory
     AnvilParseTheory AnvilBaseTheory buriKLSyntaxTheory buriKLValueTheory
     buriKLExamplesTheory AnvilRewriteLib AnvilInductLib;

val _ = new_theory "AnvilBridge1Test";

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
(* ------------------------------------------------------------------ *)

fun assert_true msg b =
  if b then () else raise Fail ("AnvilBridge1Test assertion failed: " ^ msg);

fun assert_clean_thm name th =
  let
    val _ = assert_true (name ^ ": non-empty hypotheses") (null (hyp th))
    val _ = assert_true (name ^ ": unexpected tag")
      (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
  in
    th
  end;

(* ------------------------------------------------------------------ *)
(* Test 1: Slice 1C — AnvilRewriteLib                                  *)
(* ------------------------------------------------------------------ *)

val cert_rw_sample =
  "(cert-v2 \
  \  (datatypes (datatype expr (lit int) (neg expr) (add expr expr))) \
  \  (target demo \
  \    (egraph-rewrites \
  \      (rw (+ (* (+ A B) C) (* 0 D)) (+ (* C B) (* C A))) \
  \      (rw (reverse (reverse xs)) xs))))";

val parsed_rws = AnvilRewriteLib.parse_egraph_rewrites_sexp cert_rw_sample;
val _ = assert_true "parsed 2 egraph rewrites" (length parsed_rws = 2);

val (rw0_lhs_sexp, rw0_rhs_sexp) = el 1 parsed_rws;
val start_tm = AnvilRewriteLib.sexp_to_int_term rw0_lhs_sexp;
val end_tm   = AnvilRewriteLib.sexp_to_int_term rw0_rhs_sexp;

val A = mk_var ("A", intSyntax.int_ty);
val B = mk_var ("B", intSyntax.int_ty);
val C = mk_var ("C", intSyntax.int_ty);
val D = mk_var ("D", intSyntax.int_ty);
val z0 = intSyntax.zero_tm;
val o1 = intSyntax.one_tm;
val add = intSyntax.mk_plus;
val mul = intSyntax.mk_mult;

val s0  = add (mul (add (A, B), C), mul (z0, D));
val s1  = add (mul (add (A, B), C), z0);
val s2  = mul (add (A, B), C);
val s3  = add (mul (A, C), mul (B, C));
val s4  = add (mul (C, A), mul (B, C));
val s5  = add (mul (C, A), mul (C, B));
val s6  = add (mul (C, A), mul (mul (C, B), o1));
val s7  = add (mul (o1, mul (C, A)), mul (mul (C, B), o1));
val s8  = add (z0, add (mul (o1, mul (C, A)), mul (mul (C, B), o1)));
val s9  = add (mul (o1, mul (C, A)), mul (mul (C, B), o1));
val s10 = add (mul (C, A), mul (mul (C, B), o1));
val s11 = add (mul (C, A), mul (C, B));
val s12 = add (mul (C, B), mul (C, A));

val _ = assert_true "parsed start matches s0" (aconv start_tm s0);
val _ = assert_true "parsed end matches s12"  (aconv end_tm s12);

val _ = AnvilRewriteLib.init_default_rules ();
val _ = AnvilRewriteLib.reset_stats ();

val chain12 = [
  (s0,  s1,  AnvilRewriteLib.RuleKey "int_mul_zero_l"),
  (s1,  s2,  AnvilRewriteLib.RuleKey "int_add_zero_r"),
  (s2,  s3,  AnvilRewriteLib.RuleKey "int_right_distrib"),
  (s3,  s4,  AnvilRewriteLib.RuleKey "int_mul_comm"),
  (s4,  s5,  AnvilRewriteLib.RuleKey "int_mul_comm"),
  (s5,  s6,  AnvilRewriteLib.RuleKey "int_mul_one_r"),
  (s6,  s7,  AnvilRewriteLib.RuleKey "int_mul_one_l"),
  (s7,  s8,  AnvilRewriteLib.RuleKey "int_add_zero_l"),
  (s8,  s9,  AnvilRewriteLib.RuleKey "int_add_zero_l"),
  (s9,  s10, AnvilRewriteLib.RuleKey "int_mul_one_l"),
  (s10, s11, AnvilRewriteLib.RuleKey "int_mul_one_r"),
  (s11, s12, AnvilRewriteLib.RuleKey "int_add_comm")
];

val ring_chain_raw =
  AnvilRewriteLib.replay_congruence_chain_from start_tm end_tm chain12;
val bridge1_ring_chain_thm =
  save_thm ("bridge1_ring_chain_thm",
    assert_clean_thm "bridge1_ring_chain_thm"
      (GENL [A, B, C, D] ring_chain_raw));

val chain_stats = AnvilRewriteLib.stats ();
val _ = assert_true "12-step chain had cache hits > 0" (#hits chain_stats >= 12);
val _ = assert_true "12-step chain had zero cache misses" (#misses chain_stats = 0);

(* Test prove_or_fetch_rule caching on a fresh ring identity (diff of squares) *)
val x = mk_var ("x", intSyntax.int_ty);
val y = mk_var ("y", intSyntax.int_ty);
val p = mk_var ("p", intSyntax.int_ty);
val q = mk_var ("q", intSyntax.int_ty);
val sub = intSyntax.mk_minus;

val dos_l1 = mul (add (x, y), sub (x, y));
val dos_r1 = sub (mul (x, x), mul (y, y));
val dos_l2 = mul (add (p, q), sub (p, q));
val dos_r2 = sub (mul (p, p), mul (q, q));

val _ = AnvilRewriteLib.reset_stats ();
val dos_th1 = AnvilRewriteLib.prove_or_fetch_rule (dos_l1, dos_r1);
val dos_th2 = AnvilRewriteLib.prove_or_fetch_rule (dos_l2, dos_r2);
val dos_stats = AnvilRewriteLib.stats ();
val _ = assert_true "first diff-of-squares missed once" (#misses dos_stats = 1);
val _ = assert_true "second renamed diff-of-squares hit cache" (#hits dos_stats = 1);
val bridge1_diff_squares_thm =
  save_thm ("bridge1_diff_squares_thm",
    assert_clean_thm "bridge1_diff_squares_thm" (GENL [p, q] dos_th2));
val _ = assert_clean_thm "dos_th1" dos_th1;

(* Test boolean + list cached rules via congruence replay *)
val a_b = mk_var ("a", bool);
val b_b = mk_var ("b", bool);
val bool_chain = [
  (mk_conj (mk_neg (mk_neg a_b), mk_disj (a_b, b_b)),
   mk_conj (a_b, mk_disj (a_b, b_b)),
   AnvilRewriteLib.RuleKey "bool_not_not"),
  (mk_conj (a_b, mk_disj (a_b, b_b)),
   a_b,
   AnvilRewriteLib.RuleKey "bool_and_absorb_or")
];
val bridge1_bool_chain_thm =
  save_thm ("bridge1_bool_chain_thm",
    assert_clean_thm "bridge1_bool_chain_thm"
      (GENL [a_b, b_b] (AnvilRewriteLib.replay_congruence_chain bool_chain)));

val xs = mk_var ("xs", ``:int list``);
val ys = mk_var ("ys", ``:int list``);
val zs = mk_var ("zs", ``:int list``);
val rev_tm = listSyntax.mk_reverse;
val app = listSyntax.mk_append;
val nil_int = listSyntax.mk_nil intSyntax.int_ty;
val list_chain = [
  (app (app (rev_tm (rev_tm xs), nil_int), app (ys, zs)),
   app (app (xs, nil_int), app (ys, zs)),
   AnvilRewriteLib.RuleKey "list_reverse_reverse"),
  (app (app (xs, nil_int), app (ys, zs)),
   app (xs, app (ys, zs)),
   AnvilRewriteLib.RuleKey "list_append_nil_r"),
  (app (xs, app (ys, zs)),
   app (app (xs, ys), zs),
   AnvilRewriteLib.RuleKey "list_append_assoc")
];
val bridge1_list_chain_thm =
  save_thm ("bridge1_list_chain_thm",
    assert_clean_thm "bridge1_list_chain_thm"
      (GENL [xs, ys, zs] (AnvilRewriteLib.replay_congruence_chain list_chain)));

val _ = print ("AnvilBridge1Test [1C]: chain_hits=" ^ Int.toString (#hits chain_stats) ^
               " chain_misses=" ^ Int.toString (#misses chain_stats) ^
               " dos_hits=" ^ Int.toString (#hits dos_stats) ^
               " dos_misses=" ^ Int.toString (#misses dos_stats) ^
               " cache_size=" ^ Int.toString (AnvilRewriteLib.cache_size ()) ^ "\n");

(* ------------------------------------------------------------------ *)
(* Test 2: Slice 1D — AnvilInductLib                                   *)
(* ------------------------------------------------------------------ *)

val parsed_dts = AnvilInductLib.parse_datatypes_from_cert_bytes cert_rw_sample;
val _ = assert_true "parsed 1 datatype" (length parsed_dts = 1);
val (expr_name, expr_ctors) = hd parsed_dts;
val _ = assert_true "datatype name is expr" (expr_name = "expr");
val _ = assert_true "expr has 3 constructors" (length expr_ctors = 3);

val expr_ind_pkg = AnvilInductLib.define_kl_datatype_ind expr_name expr_ctors;
val kl_valid_expr_const = #pred_const expr_ind_pkg;
val kl_valid_expr_rules = #pred_def expr_ind_pkg;
val kl_valid_expr_ind   = #ind_thm expr_ind_pkg;
val kl_valid_expr_cases = #cases_thm expr_ind_pkg;

val _ = assert_clean_thm "kl_valid_expr_rules" kl_valid_expr_rules;
val _ = assert_clean_thm "kl_valid_expr_ind"   kl_valid_expr_ind;
val _ = assert_clean_thm "kl_valid_expr_cases" kl_valid_expr_cases;

(* Distinctness of synthesized constructor tags *)
Theorem expr_tags_distinct[local]:
  t "lit" ≠ t "neg" ∧ t "lit" ≠ t "add" ∧ t "neg" ≠ t "add" ∧
  t "neg" ≠ t "lit" ∧ t "add" ≠ t "lit" ∧ t "add" ≠ t "neg"
Proof
  EVAL_TAC
QED

(* Functions defined directly over buriKLValue$value *)
Definition expr_size_def:
  expr_size (VCons (VSym tag) (VCons a VNil)) =
    (if tag = t "lit" then (case a of VNum (NInt _) => 1 | _ => 0)
     else if tag = t "neg" then 1 + expr_size a
     else 0) ∧
  expr_size (VCons (VSym tag) (VCons l (VCons r VNil))) =
    (if tag = t "add" then 1 + expr_size l + expr_size r else 0) ∧
  expr_size _ = 0
End

Definition expr_eval_def:
  expr_eval (VCons (VSym tag) (VCons a VNil)) =
    (if tag = t "lit" then (case a of VNum (NInt n) => n | _ => 0)
     else if tag = t "neg" then -(expr_eval a)
     else 0) ∧
  expr_eval (VCons (VSym tag) (VCons l (VCons r VNil))) =
    (if tag = t "add" then expr_eval l + expr_eval r else 0) ∧
  expr_eval _ = 0
End

Definition expr_opt_def:
  expr_opt (VCons (VSym tag) (VCons a VNil)) =
    (if tag = t "lit" then
       (case a of
          VNum (NInt n) => VCons (VSym (t "lit")) (VCons (VNum (NInt n)) VNil)
        | _ => VNil)
     else if tag = t "neg" then
       let e' = expr_opt a in
       case e' of
         VCons (VSym tag2) (VCons inner VNil) =>
           if tag2 = t "neg" then inner
           else VCons (VSym (t "neg")) (VCons e' VNil)
       | _ => VCons (VSym (t "neg")) (VCons e' VNil)
     else VNil) ∧
  expr_opt (VCons (VSym tag) (VCons l (VCons r VNil))) =
    (if tag = t "add" then
       VCons (VSym (t "add")) (VCons (expr_opt l) (VCons (expr_opt r) VNil))
     else VNil) ∧
  expr_opt v = v
End

(* Prove expr_size_pos directly using the synthesized kl_valid_expr_ind! *)
Theorem expr_size_pos:
  ∀e. kl_valid_expr e ⇒ 0 < expr_size e
Proof
  HO_MATCH_MP_TAC kl_valid_expr_ind >> rpt strip_tac >>
  simp [expr_size_def, expr_tags_distinct]
QED

(* Prove expr_opt preserves kl_valid_expr using kl_valid_expr_ind + kl_valid_expr_cases! *)
Theorem expr_opt_valid:
  ∀e. kl_valid_expr e ⇒ kl_valid_expr (expr_opt e)
Proof
  HO_MATCH_MP_TAC kl_valid_expr_ind >> rpt strip_tac
  >- simp [expr_opt_def, kl_valid_expr_rules]
  >- (simp [expr_opt_def, expr_tags_distinct] >>
      qpat_x_assum ‘kl_valid_expr (expr_opt _)’
        (strip_assume_tac o ONCE_REWRITE_RULE [kl_valid_expr_cases]) >>
      simp [expr_tags_distinct, kl_valid_expr_rules])
  >- simp [expr_opt_def, kl_valid_expr_rules]
QED

(* Prove eval_opt_equiv (double-negation elimination soundness) using kl_valid_expr_ind! *)
Theorem eval_opt_equiv:
  ∀e. kl_valid_expr e ⇒ expr_eval (expr_opt e) = expr_eval e
Proof
  HO_MATCH_MP_TAC (DB.fetch (current_theory ()) "kl_valid_expr_strongind") >> rpt strip_tac
  >- simp [expr_opt_def, expr_eval_def]
  >- (simp [expr_opt_def, expr_tags_distinct] >>
      drule expr_opt_valid >> strip_tac >>
      qpat_x_assum ‘kl_valid_expr (expr_opt _)’
        (strip_assume_tac o ONCE_REWRITE_RULE [kl_valid_expr_cases]) >>
      fs [expr_eval_def, expr_tags_distinct] >>
      intLib.ARITH_TAC)
  >- simp [expr_opt_def, expr_eval_def]
QED

(* Concrete double-negation sample: (neg (neg (lit 42))) *)
Theorem expr_opt_double_neg_sample:
  kl_valid_expr
    (VCons (VSym (t "neg"))
      (VCons (VCons (VSym (t "neg"))
        (VCons (VCons (VSym (t "lit")) (VCons (VNum (NInt 42)) VNil)) VNil))
      VNil)) ∧
  expr_opt
    (VCons (VSym (t "neg"))
      (VCons (VCons (VSym (t "neg"))
        (VCons (VCons (VSym (t "lit")) (VCons (VNum (NInt 42)) VNil)) VNil))
      VNil)) =
    VCons (VSym (t "lit")) (VCons (VNum (NInt 42)) VNil)
Proof
  conj_tac
  >- (rpt (irule (cj 2 kl_valid_expr_rules)) >>
      irule (cj 1 kl_valid_expr_rules))
  >> EVAL_TAC
QED

(* Zero-axiom check across current and base theories *)
val _ = assert_true "zero axioms in AnvilBridge1Test"
          (null (DB.axioms (current_theory ())));
val _ = assert_true "zero axioms in AnvilBase"
          (null (DB.axioms "AnvilBase"));
val _ = assert_true "zero axioms in AnvilParse"
          (null (DB.axioms "AnvilParse"));
val _ = assert_true "zero axioms in buriKLExamples"
          (null (DB.axioms "buriKLExamples"));
val _ = print "AnvilBridge1Test [1D]: kl_valid_expr, expr_size_pos, expr_opt_valid, eval_opt_equiv, expr_opt_double_neg_sample OK (0 axioms)\n";

val _ = export_theory ();
