structure AnvilRewriteLib =
struct
  open HolKernel Parse boolLib bossLib integerTheory listTheory
       AnvilParseTheory AnvilBaseTheory buriKLSyntaxTheory buriKLValueTheory;

  datatype sexp = Atom of string | List of sexp list;

  datatype rule_ref =
      RuleThm of thm
    | RuleKey of string
    | RuleAuto;

  (* ------------------------------------------------------------------ *)
  (* Canonical alpha/renaming-invariant keys for cached rewrite rules    *)
  (* ------------------------------------------------------------------ *)

  fun type_key ty =
    if is_vartype ty then "'" ^ dest_vartype ty
    else
      let val {Thy, Tyop, Args} = dest_thy_type ty in
        "(" ^ Thy ^ "$" ^ Tyop ^
        String.concat (map (fn a => " " ^ type_key a) Args) ^ ")"
      end;

  fun collect_fvs tm (acc, seen) =
    if is_var tm then
      if op_mem aconv tm seen then (acc, seen)
      else (acc @ [tm], tm :: seen)
    else if is_const tm then (acc, seen)
    else if is_comb tm then
      let
        val (f, a) = dest_comb tm
        val st1 = collect_fvs f (acc, seen)
      in
        collect_fvs a st1
      end
    else
      let
        val (v, b) = dest_abs tm
        val (acc1, seen1) = collect_fvs b (acc, v :: seen)
      in
        (acc1, seen)
      end;

  fun canonicalize_term tm =
    let
      val (fvs, _) = collect_fvs tm ([], [])
      fun mk_renames _ [] = []
        | mk_renames i (v :: vs) =
            (v |-> mk_var ("_v" ^ Int.toString i, type_of v)) ::
            mk_renames (i + 1) vs
      val subst = mk_renames 0 fvs
    in
      (fvs, subst, Term.subst subst tm)
    end;

  fun term_struct_key env tm =
    if is_var tm then
      (case List.find (fn (v, _) => aconv v tm) env of
         SOME (_, idx) => "B" ^ Int.toString idx
       | NONE => "V(" ^ fst (dest_var tm) ^ ":" ^ type_key (type_of tm) ^ ")")
    else if is_const tm then
      let val {Thy, Name, Ty} = dest_thy_const tm in
        "C(" ^ Thy ^ "$" ^ Name ^ ":" ^ type_key Ty ^ ")"
      end
    else if is_comb tm then
      let val (f, a) = dest_comb tm in
        "@(" ^ term_struct_key env f ^ "," ^ term_struct_key env a ^ ")"
      end
    else
      let
        val (v, b) = dest_abs tm
        val idx = length env
      in
        "\\(" ^ type_key (type_of v) ^ "." ^ term_struct_key ((v, idx) :: env) b ^ ")"
      end;

  fun canonical_pair (lhs_tm, rhs_tm) =
    let
      val pair_tm = pairSyntax.mk_pair (lhs_tm, rhs_tm)
      val (fvs, _, norm_pair) = canonicalize_term pair_tm
      val (norm_l, norm_r) = pairSyntax.dest_pair norm_pair
      val key = term_struct_key [] norm_l ^ "==" ^ term_struct_key [] norm_r
    in
      (key, fvs, norm_l, norm_r)
    end;

  fun canonical_key (lhs_tm, rhs_tm) =
    let val (k, _, _, _) = canonical_pair (lhs_tm, rhs_tm) in k end;

  (* ------------------------------------------------------------------ *)
  (* Rule cache tables and hit/miss counters                             *)
  (* ------------------------------------------------------------------ *)

  val rule_cache  : (string, thm) Redblackmap.dict ref =
    ref (Redblackmap.mkDict String.compare);
  val named_cache : (string, thm) Redblackmap.dict ref =
    ref (Redblackmap.mkDict String.compare);
  val hits_ref   : int ref = ref 0;
  val misses_ref : int ref = ref 0;
  val seeded_ref : bool ref = ref false;

  fun reset_stats () = (hits_ref := 0; misses_ref := 0);

  fun cache_hits () = !hits_ref;
  fun cache_misses () = !misses_ref;
  fun cache_size () = Redblackmap.numItems (!rule_cache);

  fun stats () =
    {hits = !hits_ref, misses = !misses_ref, size = Redblackmap.numItems (!rule_cache)};

  fun store_rule_thm canon_key th =
    rule_cache := Redblackmap.insert (!rule_cache, canon_key, th);

  fun store_named_thm name th =
    let
      val spec_th = SPEC_ALL th
      val (l, r) = dest_eq (concl spec_th)
      val ck = canonical_key (l, r)
      val _ = named_cache := Redblackmap.insert (!named_cache, name, th)
      val _ = store_rule_thm ck th
    in
      th
    end;

  fun instantiate_eq_thm cached_th lhs_tm rhs_tm =
    let
      val th0 = SPEC_ALL cached_th
      val (cl, cr) = dest_eq (concl th0)
      val (tm_s, ty_s) = match_term (pairSyntax.mk_pair (cl, cr))
                                    (pairSyntax.mk_pair (lhs_tm, rhs_tm))
      val th1 = INST_TY_TERM (tm_s, ty_s) th0
      val (l1, r1) = dest_eq (concl th1)
    in
      if aconv l1 lhs_tm andalso aconv r1 rhs_tm then th1
      else raise Fail "AnvilRewriteLib: cached theorem instantiation mismatch"
    end;

  fun prove_eq_with lhs_tm rhs_tm tac =
    let
      val eq_tm = mk_eq (lhs_tm, rhs_tm)
      val fvs = free_vars eq_tm
      val goal = list_mk_forall (fvs, eq_tm)
    in
      prove (goal, rpt gen_tac >> tac)
    end;

  fun default_rule_tac lhs_tm rhs_tm =
    let
      val ty = type_of lhs_tm
      val _ = if ty = type_of rhs_tm then ()
              else raise Fail "AnvilRewriteLib: equation sides have different types"
    in
      if ty = intSyntax.int_ty then
        FIRST [integerRingLib.INT_RING_TAC, intLib.ARITH_TAC, bossLib.SIMP_TAC (srw_ss()) []]
      else if ty = bool then
        FIRST [tautLib.TAUT_TAC, bossLib.SIMP_TAC bool_ss [], bossLib.DECIDE_TAC]
      else if listSyntax.is_list_type ty then
        FIRST [bossLib.SIMP_TAC bool_ss [listTheory.APPEND_NIL, listTheory.APPEND_ASSOC,
                                         listTheory.REVERSE_REVERSE, listTheory.APPEND],
               bossLib.SIMP_TAC (srw_ss()) []]
      else
        FIRST [bossLib.SIMP_TAC bool_ss [], bossLib.SIMP_TAC (srw_ss()) []]
    end;

  (* ------------------------------------------------------------------ *)
  (* Seeded arithmetic ring, boolean, and list identities                *)
  (* ------------------------------------------------------------------ *)

  fun seed_int_rules () =
    let
      val x = mk_var ("x", intSyntax.int_ty)
      val y = mk_var ("y", intSyntax.int_ty)
      val z = mk_var ("z", intSyntax.int_ty)
      val z0 = intSyntax.zero_tm
      val o1 = intSyntax.one_tm
      val m1 = intSyntax.term_of_int (Arbint.fromInt (~1))
      val add = intSyntax.mk_plus
      val sub = intSyntax.mk_minus
      val mul = intSyntax.mk_mult
      val neg = intSyntax.mk_negated
      val rules = [
        ("int_add_comm",        add (x, y),            add (y, x)),
        ("int_add_assoc",       add (add (x, y), z),   add (x, add (y, z))),
        ("int_add_zero_l",      add (z0, x),           x),
        ("int_add_zero_r",      add (x, z0),           x),
        ("int_add_neg_l",       add (neg x, x),        z0),
        ("int_add_neg_r",       add (x, neg x),        z0),
        ("int_sub_def_rw",      sub (x, y),            add (x, neg y)),
        ("int_sub_self",        sub (x, x),            z0),
        ("int_sub_zero_r",      sub (x, z0),           x),
        ("int_neg_neg",         neg (neg x),           x),
        ("int_mul_comm",        mul (x, y),            mul (y, x)),
        ("int_mul_assoc",       mul (mul (x, y), z),   mul (x, mul (y, z))),
        ("int_mul_zero_l",      mul (z0, x),           z0),
        ("int_mul_zero_r",      mul (x, z0),           z0),
        ("int_mul_one_l",       mul (o1, x),           x),
        ("int_mul_one_r",       mul (x, o1),           x),
        ("int_mul_neg_one_l",   mul (m1, x),           neg x),
        ("int_mul_neg_one_r",   mul (x, m1),           neg x),
        ("int_left_distrib",    mul (x, add (y, z)),   add (mul (x, y), mul (x, z))),
        ("int_right_distrib",   mul (add (x, y), z),   add (mul (x, z), mul (y, z))),
        ("int_left_factor",     add (mul (x, y), mul (x, z)), mul (x, add (y, z))),
        ("int_right_factor",    add (mul (x, z), mul (y, z)), mul (add (x, y), z))
      ]
    in
      List.app (fn (name, l, r) =>
        let
          val th = prove_eq_with l r (FIRST [integerRingLib.INT_RING_TAC, intLib.ARITH_TAC])
        in
          ignore (store_named_thm name th)
        end) rules
    end;

  fun seed_bool_rules () =
    let
      val a = mk_var ("a", bool)
      val b = mk_var ("b", bool)
      val xv = mk_var ("x", alpha)
      val yv = mk_var ("y", alpha)
      val rules = [
        ("bool_not_not",       mk_neg (mk_neg a),         a),
        ("bool_if_true",       mk_cond (T, xv, yv),       xv),
        ("bool_if_false",      mk_cond (F, xv, yv),       yv),
        ("bool_and_absorb_or", mk_conj (a, mk_disj (a, b)), a),
        ("bool_or_absorb_and", mk_disj (a, mk_conj (a, b)), a),
        ("bool_and_true_l",    mk_conj (T, a),            a),
        ("bool_and_true_r",    mk_conj (a, T),            a),
        ("bool_and_false_l",   mk_conj (F, a),            F),
        ("bool_and_false_r",   mk_conj (a, F),            F),
        ("bool_or_true_l",     mk_disj (T, a),            T),
        ("bool_or_true_r",     mk_disj (a, T),            T),
        ("bool_or_false_l",    mk_disj (F, a),            a),
        ("bool_or_false_r",    mk_disj (a, F),            a),
        ("bool_and_idem",      mk_conj (a, a),            a),
        ("bool_or_idem",       mk_disj (a, a),            a),
        ("bool_and_comm",      mk_conj (a, b),            mk_conj (b, a)),
        ("bool_or_comm",       mk_disj (a, b),            mk_disj (b, a))
      ]
    in
      List.app (fn (name, l, r) =>
        let
          val th = prove_eq_with l r (FIRST [tautLib.TAUT_TAC, bossLib.SIMP_TAC bool_ss []])
        in
          ignore (store_named_thm name th)
        end) rules
    end;

  fun seed_list_rules () =
    let
      val lst_ty = listSyntax.mk_list_type alpha
      val xs = mk_var ("xs", lst_ty)
      val ys = mk_var ("ys", lst_ty)
      val zs = mk_var ("zs", lst_ty)
      val nil_tm = listSyntax.mk_nil alpha
      val app = listSyntax.mk_append
      val rev_tm = listSyntax.mk_reverse
      val rules = [
        ("list_append_nil_l",    app (nil_tm, xs),         xs),
        ("list_append_nil_r",    app (xs, nil_tm),         xs),
        ("list_reverse_reverse", rev_tm (rev_tm xs),       xs),
        ("list_append_assoc",    app (app (xs, ys), zs),   app (xs, app (ys, zs)))
      ]
    in
      List.app (fn (name, l, r) =>
        let
          val th = prove_eq_with l r
            (bossLib.SIMP_TAC bool_ss [listTheory.APPEND_NIL, listTheory.APPEND_ASSOC,
                                       listTheory.REVERSE_REVERSE, listTheory.APPEND])
        in
          ignore (store_named_thm name th)
        end) rules
    end;

  fun init_default_rules () =
    if !seeded_ref then ()
    else
      let
        val _ = seed_int_rules ()
        val _ = seed_bool_rules ()
        val _ = seed_list_rules ()
        val _ = seeded_ref := true
      in
        ()
      end;

  fun clear_cache () =
    (rule_cache := Redblackmap.mkDict String.compare;
     named_cache := Redblackmap.mkDict String.compare;
     seeded_ref := false;
     reset_stats ());

  fun list_rule_names () =
    (init_default_rules ();
     map fst (Redblackmap.listItems (!named_cache)));

  fun register_rule name th =
    (init_default_rules (); store_named_thm name th);

  fun lookup_rule key =
    (init_default_rules ();
     case Redblackmap.peek (!named_cache, key) of
       SOME th => (hits_ref := !hits_ref + 1; SOME th)
     | NONE =>
         (case Redblackmap.peek (!rule_cache, key) of
            SOME th => (hits_ref := !hits_ref + 1; SOME th)
          | NONE => NONE));

  fun prove_or_fetch_rule_with (lhs_tm, rhs_tm) tac =
    let
      val _ = init_default_rules ()
      val (key, _, norm_l, norm_r) = canonical_pair (lhs_tm, rhs_tm)
    in
      case Redblackmap.peek (!rule_cache, key) of
        SOME cached_th =>
          (hits_ref := !hits_ref + 1;
           instantiate_eq_thm cached_th lhs_tm rhs_tm)
      | NONE =>
          let
            val _ = misses_ref := !misses_ref + 1
            val th = prove_eq_with norm_l norm_r tac
            val _ = store_rule_thm key th
          in
            instantiate_eq_thm th lhs_tm rhs_tm
          end
    end;

  fun prove_or_fetch_rule (lhs_tm, rhs_tm) =
    prove_or_fetch_rule_with (lhs_tm, rhs_tm) (default_rule_tac lhs_tm rhs_tm);

  fun prove_or_fetch_rule_keyed key lhs_tm rhs_tm tac =
    let
      val _ = init_default_rules ()
    in
      case Redblackmap.peek (!named_cache, key) of
        SOME cached_th =>
          (hits_ref := !hits_ref + 1;
           instantiate_eq_thm cached_th lhs_tm rhs_tm)
      | NONE =>
          let
            val _ = misses_ref := !misses_ref + 1
            val (_, _, norm_l, norm_r) = canonical_pair (lhs_tm, rhs_tm)
            val th = prove_eq_with norm_l norm_r tac
            val _ = store_named_thm key th
          in
            instantiate_eq_thm th lhs_tm rhs_tm
          end
    end;

  (* ------------------------------------------------------------------ *)
  (* Congruence chain replay                                             *)
  (* ------------------------------------------------------------------ *)

  fun try_root_rule rw_th lhs_tm rhs_tm =
    let
      val th0 = SPEC_ALL rw_th
      fun attempt th =
        let
          val inst = PART_MATCH lhand th lhs_tm
        in
          if aconv (rhs (concl inst)) rhs_tm then SOME inst else NONE
        end
        handle HOL_ERR _ => NONE
    in
      case attempt th0 of
        SOME res => SOME res
      | NONE => attempt (GSYM th0)
    end;

  fun prove_congr_step rw_th lhs_tm rhs_tm =
    if aconv lhs_tm rhs_tm then REFL lhs_tm
    else
      case try_root_rule rw_th lhs_tm rhs_tm of
        SOME th => th
      | NONE =>
          if is_comb lhs_tm andalso is_comb rhs_tm then
            let
              val (f1, a1) = dest_comb lhs_tm
              val (f2, a2) = dest_comb rhs_tm
            in
              if type_of f1 = type_of f2 andalso type_of a1 = type_of a2 then
                if aconv f1 f2 then AP_TERM f1 (prove_congr_step rw_th a1 a2)
                else if aconv a1 a2 then AP_THM (prove_congr_step rw_th f1 f2) a1
                else MK_COMB (prove_congr_step rw_th f1 f2,
                              prove_congr_step rw_th a1 a2)
              else
                raise Fail "AnvilRewriteLib: incompatible combination types in congruence step"
            end
          else if is_abs lhs_tm andalso is_abs rhs_tm then
            let
              val (v1, b1) = dest_abs lhs_tm
              val (v2, b2) = dest_abs rhs_tm
            in
              if type_of v1 = type_of v2 then
                let
                  val b2' = if aconv v1 v2 then b2 else Term.subst [v2 |-> v1] b2
                in
                  ABS v1 (prove_congr_step rw_th b1 b2')
                end
              else
                raise Fail "AnvilRewriteLib: incompatible abstraction types in congruence step"
            end
          else
            raise Fail ("AnvilRewriteLib: rule does not justify step:\n  " ^
                        term_to_string lhs_tm ^ "\n  -->\n  " ^ term_to_string rhs_tm);

  fun prove_step_eq rw_th lhs_tm rhs_tm =
    let
      val th =
        prove_congr_step rw_th lhs_tm rhs_tm
        handle Fail _ =>
          let
            val rw1 = PURE_ONCE_REWRITE_CONV [rw_th] lhs_tm
          in
            if aconv (rhs (concl rw1)) rhs_tm then rw1
            else
              let
                val rw2 = PURE_ONCE_REWRITE_CONV [GSYM (SPEC_ALL rw_th)] lhs_tm
              in
                if aconv (rhs (concl rw2)) rhs_tm then rw2
                else
                  let
                    val rw3 = REWRITE_CONV [rw_th] lhs_tm
                  in
                    if aconv (rhs (concl rw3)) rhs_tm then rw3
                    else raise Fail ("AnvilRewriteLib: unable to replay rewrite step:\n  " ^
                                     term_to_string lhs_tm ^ "\n  -->\n  " ^
                                     term_to_string rhs_tm)
                  end
              end
          end
      val _ = if aconv (lhs (concl th)) lhs_tm andalso aconv (rhs (concl th)) rhs_tm then ()
              else raise Fail "AnvilRewriteLib: step theorem endpoints do not match"
    in
      th
    end;

  fun resolve_rule_ref (RuleThm th) _ _ = th
    | resolve_rule_ref (RuleKey k) _ _ =
        (case lookup_rule k of
           SOME th => th
         | NONE => raise Fail ("AnvilRewriteLib: unknown rule key: " ^ k))
    | resolve_rule_ref RuleAuto lhs_tm rhs_tm =
        prove_or_fetch_rule (lhs_tm, rhs_tm);

  fun replay_congruence_chain [] =
        raise Fail "AnvilRewriteLib: empty rewrite chain"
    | replay_congruence_chain ((l0, r0, ref0) :: rest) =
        let
          val _ = init_default_rules ()
          val th0 = prove_step_eq (resolve_rule_ref ref0 l0 r0) l0 r0
          fun loop acc_th [] = acc_th
            | loop acc_th ((l, r, rref) :: steps) =
                let
                  val prev_rhs = rhs (concl acc_th)
                  val _ = if aconv prev_rhs l then ()
                          else raise Fail ("AnvilRewriteLib: broken chain link:\n  prev rhs: " ^
                                           term_to_string prev_rhs ^ "\n  next lhs: " ^
                                           term_to_string l)
                  val step_th = prove_step_eq (resolve_rule_ref rref l r) l r
                in
                  loop (TRANS acc_th step_th) steps
                end
        in
          loop th0 rest
        end;

  fun replay_congruence_chain_from start_tm end_tm steps =
    let
      val th =
        case steps of
          [] => if aconv start_tm end_tm then REFL start_tm
                else raise Fail "AnvilRewriteLib: empty chain with distinct endpoints"
        | _ => replay_congruence_chain steps
      val _ = if aconv (lhs (concl th)) start_tm andalso aconv (rhs (concl th)) end_tm then ()
              else raise Fail ("AnvilRewriteLib: chain endpoints mismatch:\n  got: " ^
                               term_to_string (concl th))
    in
      th
    end;

  (* ------------------------------------------------------------------ *)
  (* Lightweight (egraph-rewrites (rw <from> <to>) ...) parser helper    *)
  (* reusing AnvilParse$formsListN                                       *)
  (* ------------------------------------------------------------------ *)

  fun dest_kl_list tm =
    if is_const tm andalso fst (dest_const tm) = "VNil" then []
    else
      let
        val (hd_tm, args) = strip_comb tm
      in
        if is_const hd_tm andalso fst (dest_const hd_tm) = "VCons" andalso length args = 2 then
          hd args :: dest_kl_list (el 2 args)
        else
          raise Fail ("AnvilRewriteLib: expected KLambda list value, got: " ^ term_to_string tm)
      end;

  fun decode_num_list tm =
    let
      val elems = dest_cons_list tm
    in
      String.implode (map (Char.chr o numSyntax.int_of_term) elems)
    end
  and dest_cons_list tm =
    if listSyntax.is_nil tm then []
    else if listSyntax.is_cons tm then
      let val (h, t) = listSyntax.dest_cons tm in h :: dest_cons_list t end
    else
      let
        val eval_tm = rhs (concl (EVAL tm))
      in
        if listSyntax.is_nil eval_tm then []
        else if listSyntax.is_cons eval_tm then
          let val (h, t) = listSyntax.dest_cons eval_tm in h :: dest_cons_list t end
        else raise Fail ("AnvilRewriteLib: expected num list, got: " ^ term_to_string tm)
      end;

  fun decode_text_tm tm =
    let
      val (hd_tm, args) = strip_comb tm
    in
      if is_const hd_tm andalso
         (fst (dest_const hd_tm) = "of_string" orelse fst (dest_const hd_tm) = "t") andalso
         length args = 1
      then stringSyntax.fromHOLstring (hd args)
      else decode_num_list tm
    end;

  fun val_to_sexp tm =
    let
      val (hd_tm, args) = strip_comb tm
      val cname = if is_const hd_tm then fst (dest_const hd_tm) else ""
    in
      if cname = "VNil" then List []
      else if cname = "VCons" andalso length args = 2 then List (map val_to_sexp (dest_kl_list tm))
      else if cname = "VSym" andalso length args = 1 then Atom (decode_text_tm (hd args))
      else if cname = "VStr" andalso length args = 1 then Atom (decode_text_tm (hd args))
      else if cname = "VBool" andalso length args = 1 then
        Atom (if aconv (hd args) T then "true" else "false")
      else if cname = "VNum" andalso length args = 1 then
        let val (nhd, nargs) = strip_comb (hd args) in
          if is_const nhd andalso fst (dest_const nhd) = "NInt" andalso length nargs = 1 then
            Atom (Arbint.toString (intSyntax.int_of_term (hd nargs)))
          else raise Fail ("AnvilRewriteLib: unsupported number value: " ^ term_to_string tm)
        end
      else raise Fail ("AnvilRewriteLib: unsupported KLambda value: " ^ term_to_string tm)
    end;

  fun sexp_to_string (Atom s) = s
    | sexp_to_string (List xs) = "(" ^ String.concatWith " " (map sexp_to_string xs) ^ ")";

  fun parse_int_atom s =
    (case Int.fromString s of
       SOME n => SOME (intSyntax.term_of_int (Arbint.fromInt n))
     | NONE => NONE);

  fun sexp_to_int_term (Atom s) =
        (case parse_int_atom s of
           SOME n_tm => n_tm
         | NONE => mk_var (s, intSyntax.int_ty))
    | sexp_to_int_term (List [Atom "+", a, b]) =
        intSyntax.mk_plus (sexp_to_int_term a, sexp_to_int_term b)
    | sexp_to_int_term (List [Atom "-", a, b]) =
        intSyntax.mk_minus (sexp_to_int_term a, sexp_to_int_term b)
    | sexp_to_int_term (List [Atom "-", a]) =
        intSyntax.mk_negated (sexp_to_int_term a)
    | sexp_to_int_term (List [Atom "*", a, b]) =
        intSyntax.mk_mult (sexp_to_int_term a, sexp_to_int_term b)
    | sexp_to_int_term other =
        raise Fail ("AnvilRewriteLib: unsupported integer sexp: " ^ sexp_to_string other);

  fun is_vsym name tm =
    let val (hd_tm, args) = strip_comb tm in
      is_const hd_tm andalso fst (dest_const hd_tm) = "VSym" andalso
      length args = 1 andalso decode_text_tm (hd args) = name
    end;

  fun collect_rw_pairs_val form_tm =
    let
      val elems = dest_kl_list form_tm
    in
      case elems of
        head :: rest =>
          if is_vsym "rw" head then
            (case rest of
               [from_v, to_v] => [(from_v, to_v)]
             | _ => raise Fail "AnvilRewriteLib: malformed (rw <from> <to>) entry")
          else if is_vsym "egraph-rewrites" head then
            List.concat (map collect_rw_pairs_val rest)
          else if is_vsym "cert-v3" head orelse is_vsym "cert-v2" head orelse
                  is_vsym "cert-v1" head orelse is_vsym "targets" head orelse
                  is_vsym "target" head then
            List.concat (map (fn x =>
              collect_rw_pairs_val x handle Fail _ => []) rest)
          else []
      | [] => []
    end
    handle Fail _ => [];

  fun parse_egraph_rewrites_val v =
    collect_rw_pairs_val v;

  fun formsListN_of_bytes bytes =
    let
      val bytes_tm = stringSyntax.fromMLstring bytes
      val res_th = EVAL (mk_comb (``AnvilParse$formsListN``, bytes_tm))
      val res_tm = rhs (concl res_th)
    in
      if optionSyntax.is_some res_tm then
        dest_kl_list (optionSyntax.dest_some res_tm)
      else
        raise Fail "AnvilRewriteLib: formsListN failed to parse s-expression bytes"
    end;

  fun parse_egraph_rewrites_bytes bytes =
    List.concat (map parse_egraph_rewrites_val (formsListN_of_bytes bytes));

  fun parse_egraph_rewrites_sexp bytes =
    map (fn (f, t) => (val_to_sexp f, val_to_sexp t)) (parse_egraph_rewrites_bytes bytes);
end;
