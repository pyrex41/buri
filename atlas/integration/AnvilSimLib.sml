structure AnvilSimLib =
struct
  open HolKernel Parse boolLib bossLib optionTheory listTheory
       buriKLSyntaxTheory buriKLValueTheory buriKLParseTheory
       buriKLControlTheory buriKLExamplesTheory
       AnvilParseTheory AnvilBaseTheory AnvilStepLib;

  (* Parsed representation of a (sim <gen-call> <res-fn> (<params>...)) entry in cert-v2. *)
  type sim_advice =
    { target   : string
    , gen_fn   : string
    , gen_args : term list      (* KLambda expr terms from <gen-call> *)
    , res_fn   : string
    , params   : string list    (* parameter names in residual helper order *)
    , raw_call : term           (* parsed ECall expr term *)
    };

  type sim_stepper =
    { init           : unit -> unit
    , step_once_tac  : tactic
    , tau_run        : tactic
    , trans_with_tac : thm -> tactic
    };

  (* ------------------------------------------------------------------ *)
  (* Low-level KLambda value decoders (working on HOL ground terms)      *)
  (* ------------------------------------------------------------------ *)

  fun dest_num_list_str tm =
    let
      val elems = fst (listSyntax.dest_list tm)
      val chars = map (Char.chr o numSyntax.int_of_term) elems
    in
      String.implode chars
    end;

  fun dest_vsym tm =
    let val (h, args) = strip_comb tm in
      if same_const h ``VSym`` andalso length args = 1 then
        dest_num_list_str (hd args)
      else raise Fail ("AnvilSimLib: expected VSym, got " ^ term_to_string tm)
    end;

  fun dest_kl_list tm =
    let val (h, args) = strip_comb tm in
      if same_const h ``VNil`` then []
      else if same_const h ``VCons`` andalso length args = 2 then
        hd args :: dest_kl_list (el 2 args)
      else raise Fail ("AnvilSimLib: expected proper KLambda list, got " ^ term_to_string tm)
    end;

  (* ------------------------------------------------------------------ *)
  (* Parsing (sim <gen-call> <res-fn> (<params>...)) from cert-v2        *)
  (* ------------------------------------------------------------------ *)

  fun dest_vsym_tm tm =
    let val (h, args) = strip_comb tm in
      if same_const h ``VSym`` andalso length args = 1 then
        hd args
      else raise Fail ("AnvilSimLib: expected VSym, got " ^ term_to_string tm)
    end;

  fun parse_sim_entry target_name item_tm =
    case dest_kl_list item_tm of
      head_tm :: args_tms =>
        let val tag = dest_vsym head_tm in
          if tag <> "sim" then NONE
          else
            case args_tms of
              [gen_call_v, res_fn_v, params_v] =>
                let
                  val res_fn = dest_vsym res_fn_v
                  val param_sym_tms = map dest_vsym_tm (dest_kl_list params_v)
                  val params = map dest_num_list_str param_sym_tms
                  val scope_tm = listSyntax.mk_list (param_sym_tms, ``:num list``)
                  val parse_th =
                    computeLib.EVAL_CONV “buriKLParse$parse ^scope_tm (numbers ^gen_call_v)”
                  val call_tm =
                    case total (optionSyntax.dest_some o rhs o concl) parse_th of
                      SOME tm => tm
                    | NONE =>
                        raise Fail ("AnvilSimLib: failed to parse <gen-call> in sim advice for target " ^
                                    target_name ^ ": " ^ term_to_string gen_call_v)
                  val (call_hd, call_args) = strip_comb call_tm
                  val (gen_fn, gen_args) =
                    if same_const call_hd ``ECall`` andalso length call_args = 2 then
                      (dest_num_list_str (hd call_args),
                       fst (listSyntax.dest_list (el 2 call_args)))
                    else
                      raise Fail ("AnvilSimLib: <gen-call> must be an ECall form, got " ^
                                  term_to_string call_tm)
                in
                  SOME { target   = target_name
                       , gen_fn   = gen_fn
                       , gen_args = gen_args
                       , res_fn   = res_fn
                       , params   = params
                       , raw_call = call_tm }
                end
            | _ =>
                raise Fail ("AnvilSimLib: malformed (sim <gen-call> <res-fn> (<params>...)) in target " ^
                            target_name)
        end
    | [] => NONE;

  fun parse_target_items item_tm =
    case dest_kl_list item_tm of
      head_tm :: rest =>
        let val tag = dest_vsym head_tm in
          if tag = "targets" then
            List.concat (map parse_target_items rest)
          else if tag = "target" then
            (case rest of
               fn_v :: entries =>
                 let val target_name = dest_vsym fn_v in
                   List.mapPartial (parse_sim_entry target_name) entries
                 end
             | _ => raise Fail "AnvilSimLib: malformed (target ...) entry in cert-v2")
          else []
        end
    | [] => [];

  (* Reuse AnvilParseTheory.formsListN (imported by AnvilBaseTheory) to parse cert-v2 bytes. *)
  fun parseSimAdviceBytes bytes_tm =
    let
      val forms_th = computeLib.EVAL_CONV “formsListN ^bytes_tm”
      val top_v =
        case total (optionSyntax.dest_some o rhs o concl) forms_th of
          SOME tm => tm
        | NONE => raise Fail "AnvilSimLib: formsListN failed to parse cert-v2 bytes"
    in
      case dest_kl_list top_v of
        [cert_form] =>
          (case dest_kl_list cert_form of
             hdr_v :: body_items =>
               let val hdr = dest_vsym hdr_v in
                 if hdr = "cert-v3" orelse hdr = "cert-v2" orelse hdr = "cert-v1" then
                   List.concat (map parse_target_items body_items)
                 else raise Fail ("AnvilSimLib: expected cert-v3/cert-v2/cert-v1 header, got " ^ hdr)
               end
           | [] => raise Fail "AnvilSimLib: empty certificate form")
      | _ => raise Fail "AnvilSimLib: certificate must contain a single top-level form"
    end;

  fun parseSimAdviceFile path =
    parseSimAdviceBytes (AnvilStepLib.bytes path);

  fun parseSimAdviceForTarget target_name bytes_tm =
    List.filter (fn a => #target a = target_name) (parseSimAdviceBytes bytes_tm);

  (* ------------------------------------------------------------------ *)
  (* Simulation relation construction from (sim ...) metadata            *)
  (* ------------------------------------------------------------------ *)

  fun mk_t_name s =
    mk_comb (``t``, stringSyntax.fromMLstring s);

  fun mk_env_list bindings =
    let
      val pair_ty = pairSyntax.mk_prod (``:num list``, ``:value``)
      val pairs = map (fn (nm, v_tm) => pairSyntax.mk_pair (mk_t_name nm, v_tm)) bindings
    in
      listSyntax.mk_list (pairs, pair_ty)
    end;

  fun mk_config ctl_tm kont_tm mem_tm =
    TypeBase.mk_record (``:config``,
      [("ctl", ctl_tm), ("kont", kont_tm), ("mem", mem_tm)]);

  (* Build the KLambda ECall expression for the residual helper from advice. *)
  fun advice_res_call (advice : sim_advice) arg_exprs =
    let
      val fn_tm = mk_t_name (#res_fn advice)
      val args_tm = listSyntax.mk_list (arg_exprs, ``:expr``)
    in
      list_mk_comb (``ECall``, [fn_tm, args_tm])
    end;

  (* Build a HOL simulation relation R : config -> config -> bool from (sim ...) advice.
     The generated relation includes the Ret/Ret base disjunct so it directly satisfies
     AnvilSimTheory.is_tau_sim. *)
  fun mk_sim_rel { advice     : sim_advice
                 , state_vars : term list
                 , spec_env   : (string * term) list
                 , res_env_of : string -> term
                 , spec_body  : term
                 , res_body   : term
                 , spec_mem   : term
                 , res_mem    : term } =
    let
      val c_s = mk_var ("c_s", ``:config``)
      val c_r = mk_var ("c_r", ``:config``)
      val v   = mk_var ("v", ``:value``)
      val nil_kont = listSyntax.mk_nil ``:frame``
      val spec_env_tm = mk_env_list spec_env
      val res_env_tm  = mk_env_list (map (fn p => (p, res_env_of p)) (#params advice))
      val cfg_s_loop = mk_config (list_mk_comb (``Eval``, [spec_env_tm, spec_body])) nil_kont spec_mem
      val cfg_r_loop = mk_config (list_mk_comb (``Eval``, [res_env_tm,  res_body]))  nil_kont res_mem
      val loop_body = mk_conj (mk_eq (c_s, cfg_s_loop), mk_eq (c_r, cfg_r_loop))
      val loop_disj = list_mk_exists (state_vars, loop_body)
      val cfg_s_ret = mk_config (mk_comb (``Ret``, v)) nil_kont spec_mem
      val cfg_r_ret = mk_config (mk_comb (``Ret``, v)) nil_kont res_mem
      val ret_disj  = mk_exists (v, mk_conj (mk_eq (c_s, cfg_s_ret), mk_eq (c_r, cfg_r_ret)))
    in
      list_mk_abs ([c_s, c_r], mk_disj (loop_disj, ret_disj))
    end;

  (* ------------------------------------------------------------------ *)
  (* One-step tau_reach verification helper using AnvilStepLib           *)
  (* ------------------------------------------------------------------ *)

  (* Local positive-step tau_reach lemma so AnvilSimLib needs no AnvilSimTheory cycle. *)
  local
    val tau_reach_step_pos_local = prove(
      “∀c1 c2 c3.
         next P0 c1 = MTau c2 ⇒
         (∃k. tau_reach k c2 c3) ⇒
         ∃k. 0 < k ∧ tau_reach k c1 c3”,
      rpt strip_tac >> qexists_tac ‘SUC k’ >> simp [] >>
      irule (cj 2 tau_reach_rules) >> simp []);
  in
    (* Tactic executing one positive MTau step on `∃k. 0 < k ∧ tau_reach k c c'`. *)
    fun step_once_pos_tac (stepper : sim_stepper) (asl, w) =
      let
        val _ = #init stepper ()
        val (_, body) = dest_exists w
        val (_, reach_tm) = dest_conj body
        val c1 = el 2 (snd (strip_comb reach_tm))
        val nxt_th = computeLib.EVAL_CONV “next P0 ^c1”
        val rhs_tm = rhs (concl nxt_th)
        val (hd_tm, _) = strip_comb rhs_tm
        val _ = if same_const hd_tm ``MTau`` then () else failwith "not MTau"
      in
        MATCH_MP_TAC (MATCH_MP tau_reach_step_pos_local nxt_th) (asl, w)
      end;

    (* Tactic closing a positive-step goal `∃k. 0 < k ∧ tau_reach k c c'` via stepper. *)
    fun tau_pos_tac (stepper : sim_stepper) tail_tac =
      step_once_pos_tac stepper >>
      #tau_run stepper >>
      tail_tac;

    (* Prove a single-side positive-step tau_reach preservation theorem.
       `pre_rewrites` are expanded before stepping (e.g. body/tail definitions).
       `post_tac` normalizes the reached state and closes `∃k. tau_reach k c_mid c_end`. *)
    fun prove_sim_step { stepper      : sim_stepper
                       , goal         : term
                       , pre_rewrites : thm list
                       , post_tac     : tactic } =
      prove(
        goal,
        rpt gen_tac >>
        simp pre_rewrites >>
        tau_pos_tac stepper post_tac);

    (* Build a simulation stepper wrapping AnvilStepLib.mk_eval_step_tac. *)
    fun mk_sim_stepper args : sim_stepper =
      AnvilStepLib.mk_eval_step_tac args;
  end;
end;
