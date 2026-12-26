structure AnvilStepLib =
struct
  open HolKernel Parse boolLib bossLib AnvilBaseTheory buriKLSyntaxTheory
       buriKLControlTheory buriKLExamplesTheory;

  fun bytes path =
    let val f = BinIO.openIn path
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;

  fun repeat_n 0 _ = ALL_TAC
    | repeat_n n tac = tac >> repeat_n (n - 1) tac;

  fun eval_step_once_tac (asl, w) =
    let
      val (_, body) = dest_exists w
      val c1 = el 2 (snd (strip_comb body))
      val nxt_th = EVAL “next P0 ^c1”
      val rhs_tm = rhs (concl nxt_th)
      val (hd_tm, _) = strip_comb rhs_tm
      val _ = if same_const hd_tm ``MTau`` then () else failwith "not MTau"
    in
      MATCH_MP_TAC (MATCH_MP tau_reach_step nxt_th) (asl, w)
    end;

  fun is_t_app tm =
    is_comb tm andalso same_const (rator tm) ``t``;

  val eval_t_conv =
    ONCE_DEPTH_CONV (fn tm => if is_t_app tm then computeLib.EVAL_CONV tm else failwith "not t");

  fun trans_with_tac th (asl, w) =
    let
      val (_, body) = dest_exists w
      val c1 = el 2 (snd (strip_comb body))
      val (qvs, _) = strip_forall (concl th)
      val th' = SPEC_ALL th
      val (_, th_r) = dest_exists (concl th')
      val th_c1_orig = el 2 (snd (strip_comb th_r))
      val c1_eq = eval_t_conv th_c1_orig handle UNCHANGED => REFL th_c1_orig
      val th_c1 = rhs (concl c1_eq)
      val fixed = HOLset.difference (FVL [th_c1] empty_tmset, HOLset.fromList Term.compare qvs)
      val (tm_s, ty_s) =
        match_terml [] fixed th_c1 c1
        handle HOL_ERR _ => match_terml [] fixed th_c1_orig c1
      val used_eq = if can (match_terml [] fixed th_c1) c1 then c1_eq else REFL th_c1_orig
      val inst_th = INST_TY_TERM (tm_s, ty_s) th'
      val inst_c1_eq = INST_TY_TERM (tm_s, ty_s) used_eq
      val inst_th' = PURE_ONCE_REWRITE_RULE [inst_c1_eq] inst_th
    in
      HO_MATCH_MP_TAC (MATCH_MP tau_reach_trans_ex inst_th') (asl, w)
    end;

  fun mk_eval_step_tac {del_consts, heap_thms, lookup_thms} =
    let
      val ready = ref false
      fun init () =
        if !ready then () else
          let
            val _ = computeLib.del_consts del_consts
            val eval_lhs = CONV_RULE (LAND_CONV computeLib.EVAL_CONV)
            val _ = computeLib.add_funs
              ([int_of_num_suc_eq_0, int_of_num_0_eq_suc] @
               heap_thms @
               map eval_lhs lookup_thms)
            val _ = ready := true
          in () end
      fun step_once_tac (asl, w) =
        let
          val _ = init ()
          val (_, body) = dest_exists w
          val c1 = el 2 (snd (strip_comb body))
          val nxt_th = computeLib.EVAL_CONV “next P0 ^c1”
          val rhs_tm = rhs (concl nxt_th)
          val (hd_tm, _) = strip_comb rhs_tm
          val _ = if same_const hd_tm ``MTau`` then () else failwith "not MTau"
        in
          MATCH_MP_TAC (MATCH_MP tau_reach_step nxt_th) (asl, w)
        end
      val tau_run = rpt step_once_tac
      fun trans_tac th g = (init (); trans_with_tac th g)
    in
      {init = init, step_once_tac = step_once_tac, tau_run = tau_run, trans_with_tac = trans_tac}
    end;

  fun clean_thm thy t exp =
    aconv (concl t) exp andalso null (hyp t) andalso null (free_vars (concl t))
    andalso (Tag.isDisk (Thm.tag t) orelse Tag.isEmpty (Thm.tag t))
    andalso null (DB.axioms thy)
    andalso null (DB.axioms "AnvilBase")
    andalso null (DB.axioms "AnvilParse")
    andalso null (DB.axioms "buriKLExamples");
end;
