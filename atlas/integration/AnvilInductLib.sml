structure AnvilInductLib =
struct
  open HolKernel Parse boolLib bossLib listTheory
       AnvilParseTheory AnvilBaseTheory buriKLSyntaxTheory buriKLValueTheory
       buriKLExamplesTheory;

  type ctor_spec = string * string list;
  type datatype_spec = string * ctor_spec list;

  (* ------------------------------------------------------------------ *)
  (* KLambda value s-expression helpers (reusing AnvilParse$formsListN)  *)
  (* ------------------------------------------------------------------ *)

  val value_ty : hol_type = ``:value``;
  val text_ty  : hol_type = ``:num list``;

  val VNum_tm  : term = ``buriKLValue$VNum``;
  val NInt_tm  : term = ``buriKLSyntax$NInt``;
  val VSym_tm  : term = ``buriKLValue$VSym``;
  val VBool_tm : term = ``buriKLValue$VBool``;
  val VStr_tm  : term = ``buriKLValue$VStr``;
  val VNil_tm  : term = ``buriKLValue$VNil``;
  val VCons_tm : term = ``buriKLValue$VCons``;
  val t_tm     : term = ``buriKLExamples$t``;

  fun mk_vcons a b = list_mk_comb (VCons_tm, [a, b]);

  fun mk_kl_list [] = VNil_tm
    | mk_kl_list (x :: xs) = mk_vcons x (mk_kl_list xs);

  fun mk_tag_sym name =
    mk_comb (VSym_tm, mk_comb (t_tm, stringSyntax.fromMLstring name));

  fun mk_ctor_val name args =
    mk_vcons (mk_tag_sym name) (mk_kl_list args);

  fun dest_kl_list tm =
    if is_const tm andalso fst (dest_const tm) = "VNil" then []
    else
      let
        val (hd_tm, args) = strip_comb tm
      in
        if is_const hd_tm andalso fst (dest_const hd_tm) = "VCons" andalso length args = 2 then
          hd args :: dest_kl_list (el 2 args)
        else
          raise Fail ("AnvilInductLib: expected KLambda list value, got: " ^ term_to_string tm)
      end;

  fun dest_cons_list tm =
    if listSyntax.is_nil tm then []
    else if listSyntax.is_cons tm then
      let val (h, tl) = listSyntax.dest_cons tm in h :: dest_cons_list tl end
    else
      let val ev = rhs (concl (EVAL tm)) in
        if listSyntax.is_nil ev then []
        else if listSyntax.is_cons ev then
          let val (h, tl) = listSyntax.dest_cons ev in h :: dest_cons_list tl end
        else raise Fail ("AnvilInductLib: expected num list, got: " ^ term_to_string tm)
      end;

  fun decode_text_tm tm =
    let
      val (hd_tm, args) = strip_comb tm
    in
      if is_const hd_tm andalso
         (fst (dest_const hd_tm) = "of_string" orelse fst (dest_const hd_tm) = "t") andalso
         length args = 1
      then stringSyntax.fromHOLstring (hd args)
      else String.implode (map (Char.chr o numSyntax.int_of_term) (dest_cons_list tm))
    end;

  fun dest_vsym tm =
    let val (hd_tm, args) = strip_comb tm in
      if is_const hd_tm andalso fst (dest_const hd_tm) = "VSym" andalso length args = 1 then
        decode_text_tm (hd args)
      else raise Fail ("AnvilInductLib: expected VSym, got: " ^ term_to_string tm)
    end;

  fun is_vsym name tm =
    (dest_vsym tm = name) handle Fail _ => false;

  (* ------------------------------------------------------------------ *)
  (* Parsing (datatypes (datatype <name> (<ctor> <field-types>...) ...)) *)
  (* from cert-v2 via AnvilParse$formsListN                              *)
  (* ------------------------------------------------------------------ *)

  fun parse_ctor_val tm : ctor_spec =
    case dest_kl_list tm of
      tag_tm :: field_tms =>
        (dest_vsym tag_tm, map dest_vsym field_tms)
    | [] => raise Fail "AnvilInductLib: empty constructor specification in datatype";

  fun parse_datatype_val tm : datatype_spec =
    case dest_kl_list tm of
      hdr :: name_tm :: ctor_tms =>
        if is_vsym "datatype" hdr then
          let
            val dt_name = dest_vsym name_tm
            val ctors = map parse_ctor_val ctor_tms
          in
            if null ctors then
              raise Fail ("AnvilInductLib: datatype " ^ dt_name ^ " has no constructors")
            else (dt_name, ctors)
          end
        else raise Fail "AnvilInductLib: expected (datatype <name> ...)"
    | _ => raise Fail "AnvilInductLib: malformed (datatype ...) form";

  fun collect_datatypes_val tm : datatype_spec list =
    case dest_kl_list tm of
      hdr :: rest =>
        if is_vsym "datatype" hdr then [parse_datatype_val tm]
        else if is_vsym "datatypes" hdr then map parse_datatype_val rest
        else if is_vsym "cert-v3" hdr orelse is_vsym "cert-v2" hdr orelse is_vsym "cert-v1" hdr then
          List.concat (map (fn x => collect_datatypes_val x handle Fail _ => []) rest)
        else []
    | [] => [];

  fun formsListN_of_bytes bytes =
    let
      val bytes_tm = stringSyntax.fromMLstring bytes
      val res_th = EVAL (mk_comb (``AnvilParse$formsListN``, bytes_tm))
      val res_tm = rhs (concl res_th)
    in
      if optionSyntax.is_some res_tm then
        dest_kl_list (optionSyntax.dest_some res_tm)
      else
        raise Fail "AnvilInductLib: formsListN failed to parse cert-v2 bytes"
    end;

  fun parse_datatypes_from_cert_bytes bytes : datatype_spec list =
    List.concat (map collect_datatypes_val (formsListN_of_bytes bytes));

  (* ------------------------------------------------------------------ *)
  (* Synthesizing kl_valid_<T> : value -> bool and structural induction  *)
  (* ------------------------------------------------------------------ *)

  fun sanitize_ident s =
    String.map (fn c =>
      if Char.isAlphaNum c orelse c = #"_" then c else #"_") s;

  fun field_clause env idx ftype =
    let
      val sfx = Int.toString idx
    in
      case ftype of
        "int" =>
          let val n = mk_var ("n" ^ sfx, intSyntax.int_ty) in
            ([n], mk_comb (VNum_tm, mk_comb (NInt_tm, n)), [])
          end
      | "number" =>
          let val n = mk_var ("n" ^ sfx, intSyntax.int_ty) in
            ([n], mk_comb (VNum_tm, mk_comb (NInt_tm, n)), [])
          end
      | "bool" =>
          let val b = mk_var ("b" ^ sfx, bool) in
            ([b], mk_comb (VBool_tm, b), [])
          end
      | "boolean" =>
          let val b = mk_var ("b" ^ sfx, bool) in
            ([b], mk_comb (VBool_tm, b), [])
          end
      | "string" =>
          let val s = mk_var ("s" ^ sfx, text_ty) in
            ([s], mk_comb (VStr_tm, s), [])
          end
      | "symbol" =>
          let val s = mk_var ("s" ^ sfx, text_ty) in
            ([s], mk_comb (VSym_tm, s), [])
          end
      | "nil" => ([], VNil_tm, [])
      | "unit" => ([], VNil_tm, [])
      | "any" =>
          let val v = mk_var ("v" ^ sfx, value_ty) in
            ([v], v, [])
          end
      | "value" =>
          let val v = mk_var ("v" ^ sfx, value_ty) in
            ([v], v, [])
          end
      | "val" =>
          let val v = mk_var ("v" ^ sfx, value_ty) in
            ([v], v, [])
          end
      | other =>
          (case List.find (fn (nm, _) => nm = other) env of
             SOME (_, pred_tm) =>
               let val v = mk_var ("v" ^ sfx, value_ty) in
                 ([v], v, [mk_comb (pred_tm, v)])
               end
           | NONE =>
               raise Fail ("AnvilInductLib: unknown field type '" ^ other ^
                           "' in datatype definition"))
    end;

  fun mk_ctor_rule env pred_var (ctor_name, field_types) =
    let
      fun build _ [] (qs, args, hyps) = (qs, args, hyps)
        | build i (ft :: fts) (qs, args, hyps) =
            let val (q1, a1, h1) = field_clause env i ft in
              build (i + 1) fts (qs @ q1, args @ [a1], hyps @ h1)
            end
      val (qvars, arg_tms, hyp_tms) = build 0 field_types ([], [], [])
      val concl_tm = mk_comb (pred_var, mk_ctor_val ctor_name arg_tms)
      val body_tm =
        if null hyp_tms then concl_tm
        else mk_imp (list_mk_conj hyp_tms, concl_tm)
    in
      list_mk_forall (qvars, body_tm)
    end;

  fun define_kl_datatype_ind_with_env external_env dt_name ctors =
    let
      val _ = if null ctors then
                raise Fail ("AnvilInductLib: datatype " ^ dt_name ^ " must have >= 1 constructor")
              else ()
      val pred_name = "kl_valid_" ^ sanitize_ident dt_name
      val pred_var = mk_var (pred_name, value_ty --> bool)
      val env = (dt_name, pred_var) :: external_env
      val rule_tms = map (mk_ctor_rule env pred_var) ctors
      val rules_tm = list_mk_conj rule_tms
      val (rules_thm, ind_thm, cases_thm) =
        IndDefLib.Hol_mono_reln pred_name (!IndDefLib.the_monoset) (rules_tm, [])
      val pred_const = prim_mk_const {Thy = current_theory (), Name = pred_name}
    in
      {pred_const = pred_const,
       pred_def   = rules_thm,
       ind_thm    = ind_thm,
       cases_thm  = cases_thm}
    end;

  fun define_kl_datatype_ind dt_name ctors =
    define_kl_datatype_ind_with_env [] dt_name ctors;
end;
