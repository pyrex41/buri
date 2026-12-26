load "buriShen0CoreTheory";
load "buriShen0ValueTheory";
open HolKernel Parse boolLib bossLib buriShen0CoreTheory buriShen0ValueTheory;

val _ = (let
  fun checkAxioms () =
    if null (DB.axioms "buriShen0Core") andalso null (DB.axioms "buriShen0Value")
    then ()
    else raise Fail "unexpected axioms in buriShen0Core or buriShen0Value"

  fun checkThm thy name expected =
    let
      val th = DB.fetch thy name
      val ok =
        aconv (concl th) expected
        andalso null (hyp th)
        andalso null (free_vars (concl th))
        andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
        andalso null (DB.axioms "buriShen0Core")
        andalso null (DB.axioms "buriShen0Value")
    in
      if ok then print ("PASS " ^ thy ^ "." ^ name ^ "\n")
      else raise Fail ("audit failed for " ^ thy ^ "." ^ name)
    end

  val _ = checkAxioms ()

  val checks = [
    ("buriShen0Core", "s0_eval_mono",
      “∀f1 f2 p env e v. s0_eval f1 p env e = SOME v ∧ f1 ≤ f2 ⇒ s0_eval f2 p env e = SOME v”),

    ("buriShen0Value", "eval_tag",
      “∀x. s0_eval 1 value_prog [] (S0Call "tag" [S0LitW x]) = SOME (S0Word (vtag x))”),
    ("buriShen0Value", "eval_ptr",
      “∀x. s0_eval 1 value_prog [] (S0Call "ptr" [S0LitW x]) = SOME (S0Word (vptr x))”),
    ("buriShen0Value", "eval_pointerp",
      “∀x. s0_eval 2 value_prog [] (S0Call "pointer?" [S0LitW x]) = SOME (S0Bool (vis_pointer x))”),
    ("buriShen0Value", "eval_fixp",
      “∀x. s0_eval 1 value_prog [] (S0Call "fix?" [S0LitW x]) = SOME (S0Bool (vis_fix x))”),
    ("buriShen0Value", "eval_fix",
      “∀n. s0_eval 1 value_prog [] (S0Call "fix" [S0LitW n]) = SOME (S0Word (vfix n))”),
    ("buriShen0Value", "eval_fixval",
      “∀x. s0_eval 1 value_prog [] (S0Call "fixval" [S0LitW x]) = SOME (S0Word (vfixval x))”),
    ("buriShen0Value", "eval_header",
      “∀t n. s0_eval 1 value_prog [] (S0Call "header" [S0LitW t; S0LitW n]) = SOME (S0Word (vheader t n))”),
    ("buriShen0Value", "eval_headerp",
      “∀h. s0_eval 1 value_prog [] (S0Call "header?" [S0LitW h]) = SOME (S0Bool (vis_header h))”),
    ("buriShen0Value", "eval_type",
      “∀h. s0_eval 1 value_prog [] (S0Call "type" [S0LitW h]) = SOME (S0Word (vtype h))”),
    ("buriShen0Value", "eval_size",
      “∀h. s0_eval 1 value_prog [] (S0Call "size" [S0LitW h]) = SOME (S0Word (vsize h))”),
    ("buriShen0Value", "eval_extent",
      “∀t n. s0_eval 1 value_prog [] (S0Call "extent" [S0LitW t; S0LitW n]) = SOME (S0Word (vextent t n))”),
    ("buriShen0Value", "eval_words",
      “∀h. s0_eval 3 value_prog [] (S0Call "words" [S0LitW h]) = SOME (S0Word (vwords h))”),
    ("buriShen0Value", "eval_first",
      “∀h. s0_eval 2 value_prog [] (S0Call "first" [S0LitW h]) = SOME (S0Word (vfirst h))”),
    ("buriShen0Value", "eval_count",
      “∀h. s0_eval 2 value_prog [] (S0Call "count" [S0LitW h]) = SOME (S0Word (vcount h))”),

    ("buriShen0Value", "fix_is_fix",
      “∀n:word64. vis_fix (vfix n)”),
    ("buriShen0Value", "fix_not_pointer",
      “∀n:word64. ¬vis_pointer (vfix n)”),
    ("buriShen0Value", "fix_not_header",
      “∀n:word64. ¬vis_header (vfix n)”),
    ("buriShen0Value", "fixval_fix",
      “∀n:word64. ((63 >< 61) n = (0w:word3) ∨ (63 >< 61) n = (7w:word3)) ⇒ vfixval (vfix n) = n”),
    ("buriShen0Value", "fix_fits_iff",
      “∀n:word64. ((63 >< 61) n = (0w:word3) ∨ (63 >< 61) n = (7w:word3)) ⇔ -(1w << 61) <= n ∧ n < (1w << 61)”),
    ("buriShen0Value", "header_is_header",
      “∀t n:word64. vis_header (vheader t n)”),
    ("buriShen0Value", "header_not_pointer",
      “∀t n:word64. ¬vis_pointer (vheader t n)”),
    ("buriShen0Value", "header_not_fix",
      “∀t n:word64. ¬vis_fix (vheader t n)”),
    ("buriShen0Value", "type_header",
      “∀t n:word64. t <+ 16w ⇒ vtype (vheader t n) = t”),
    ("buriShen0Value", "size_header",
      “∀t n:word64. t <+ 32w ∧ n <+ (1w << 56) ⇒ vsize (vheader t n) = n”),
    ("buriShen0Value", "ptr_aligned",
      “∀x:word64. (vptr x && 7w) = 0w”),
    ("buriShen0Value", "ptr_idem",
      “∀x:word64. vptr (vptr x) = vptr x”),
    ("buriShen0Value", "words_ge_2",
      “∀t n:word64. 1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒ 2w <=+ vwords (vheader t n)”),
    ("buriShen0Value", "managed_slots_in_bounds",
      “∀t n:word64. 1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒ vfirst (vheader t n) + vcount (vheader t n) <=+ vwords (vheader t n)”),
    ("buriShen0Value", "pair_slots_in_bounds",
      “∀h:word64. ¬vis_header h ⇒ vwords h = 2w ∧ vfirst h = 0w ∧ vcount h = 2w ∧ vfirst h + vcount h <=+ vwords h”)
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
