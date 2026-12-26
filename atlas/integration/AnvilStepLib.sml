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

  (* Shared minimal JSON scanner for extracting target names from certificate.json. *)
  local
    datatype jtok = LBrace | RBrace | LBrack | RBrack | Colon | Comma
                  | JStr of string | Other

    fun readAll path =
      let
        val ins = TextIO.openIn path
        val txt = TextIO.inputAll ins
        val _ = TextIO.closeIn ins
      in txt end

    fun hexVal c =
      if #"0" <= c andalso c <= #"9" then SOME (Char.ord c - Char.ord #"0")
      else if #"a" <= c andalso c <= #"f" then SOME (10 + Char.ord c - Char.ord #"a")
      else if #"A" <= c andalso c <= #"F" then SOME (10 + Char.ord c - Char.ord #"A")
      else NONE

    fun encodeUtf8Bmp cp acc =
      if cp < 128 then Char.chr cp :: acc
      else if cp < 2048 then
        Char.chr (128 + (cp mod 64)) :: Char.chr (192 + (cp div 64)) :: acc
      else
        Char.chr (128 + (cp mod 64)) ::
        Char.chr (128 + ((cp div 64) mod 64)) ::
        Char.chr (224 + (cp div 4096)) :: acc

    fun lexJson s =
      let
        val n = String.size s
        fun isWs c = c = #" " orelse c = #"\t" orelse c = #"\r" orelse c = #"\n"
        fun isDelim c =
          isWs c orelse c = #"{" orelse c = #"}" orelse c = #"[" orelse
          c = #"]" orelse c = #":" orelse c = #"," orelse c = #"\""
        fun scanStr i acc =
          if i >= n then raise Fail "AnvilStepLib: unterminated JSON string"
          else
            let val c = String.sub (s, i) in
              if c = #"\"" then (String.implode (List.rev acc), i + 1)
              else if c = #"\\" then
                if i + 1 >= n then raise Fail "AnvilStepLib: trailing backslash in JSON string"
                else
                  let val e = String.sub (s, i + 1) in
                    if e = #"u" then
                      if i + 5 >= n then raise Fail "AnvilStepLib: short \\uXXXX escape"
                      else
                        (case (hexVal (String.sub (s, i + 2)),
                               hexVal (String.sub (s, i + 3)),
                               hexVal (String.sub (s, i + 4)),
                               hexVal (String.sub (s, i + 5))) of
                           (SOME d0, SOME d1, SOME d2, SOME d3) =>
                             let val cp = ((d0 * 16 + d1) * 16 + d2) * 16 + d3 in
                               scanStr (i + 6) (encodeUtf8Bmp cp acc)
                             end
                         | _ => raise Fail "AnvilStepLib: invalid \\uXXXX escape")
                    else
                      let
                        val ch =
                          case e of
                            #"\"" => #"\""
                          | #"\\" => #"\\"
                          | #"/"  => #"/"
                          | #"b"  => #"\b"
                          | #"f"  => #"\f"
                          | #"n"  => #"\n"
                          | #"r"  => #"\r"
                          | #"t"  => #"\t"
                          | _     => e
                      in scanStr (i + 2) (ch :: acc) end
                  end
              else scanStr (i + 1) (c :: acc)
            end
        fun skipOther i =
          if i >= n orelse isDelim (String.sub (s, i)) then i
          else skipOther (i + 1)
        fun loop i acc =
          if i >= n then List.rev acc
          else
            let val c = String.sub (s, i) in
              if isWs c then loop (i + 1) acc
              else if c = #"{" then loop (i + 1) (LBrace :: acc)
              else if c = #"}" then loop (i + 1) (RBrace :: acc)
              else if c = #"[" then loop (i + 1) (LBrack :: acc)
              else if c = #"]" then loop (i + 1) (RBrack :: acc)
              else if c = #":" then loop (i + 1) (Colon :: acc)
              else if c = #"," then loop (i + 1) (Comma :: acc)
              else if c = #"\"" then
                let val (str, j) = scanStr (i + 1) [] in loop j (JStr str :: acc) end
              else loop (skipOther (i + 1)) (Other :: acc)
            end
      in loop 0 [] end

    fun skipVal [] = raise Fail "AnvilStepLib: unexpected EOF in JSON value"
      | skipVal (LBrace :: rest) = skipObj rest
      | skipVal (LBrack :: rest) = skipArr rest
      | skipVal (_ :: rest) = rest
    and skipObj (RBrace :: rest) = rest
      | skipObj (JStr _ :: Colon :: rest) =
          (case skipVal rest of
             Comma :: rest' => skipObj rest'
           | RBrace :: rest' => rest'
           | _ => raise Fail "AnvilStepLib: malformed JSON object")
      | skipObj _ = raise Fail "AnvilStepLib: malformed JSON object"
    and skipArr (RBrack :: rest) = rest
      | skipArr rest =
          (case skipVal rest of
             Comma :: rest' => skipArr rest'
           | RBrack :: rest' => rest'
           | _ => raise Fail "AnvilStepLib: malformed JSON array")

    fun parseTargetObj (RBrace :: rest) fnOpt = (fnOpt, rest)
      | parseTargetObj (JStr k :: Colon :: rest) fnOpt =
          let
            val (fnOpt', rest1) =
              if k = "fn" then
                (case rest of
                   JStr v :: rest' => (SOME v, rest')
                 | _ => (fnOpt, skipVal rest))
              else (fnOpt, skipVal rest)
          in
            case rest1 of
              Comma :: rest2 => parseTargetObj rest2 fnOpt'
            | RBrace :: rest2 => (fnOpt', rest2)
            | _ => raise Fail "AnvilStepLib: malformed target object in certificate.json"
          end
      | parseTargetObj _ _ =
          raise Fail "AnvilStepLib: malformed target object in certificate.json"

    fun parseTargetsArr (RBrack :: rest) acc = (List.rev acc, rest)
      | parseTargetsArr (LBrace :: rest) acc =
          let
            val (fnOpt, rest1) = parseTargetObj rest NONE
            val acc' = case fnOpt of SOME nm => nm :: acc | NONE => acc
          in
            case rest1 of
              Comma :: rest2 => parseTargetsArr rest2 acc'
            | RBrack :: rest2 => (List.rev acc', rest2)
            | _ => raise Fail "AnvilStepLib: malformed targets array in certificate.json"
          end
      | parseTargetsArr _ _ =
          raise Fail "AnvilStepLib: malformed targets array in certificate.json"

    fun parseTopObj (RBrace :: rest) acc = (acc, rest)
      | parseTopObj (JStr k :: Colon :: rest) acc =
          let
            val (acc', rest1) =
              if k = "targets" then
                (case rest of
                   LBrack :: rest' =>
                     let val (names, rest'') = parseTargetsArr rest' [] in (names, rest'') end
                 | _ => raise Fail "AnvilStepLib: targets field must be a JSON array")
              else (acc, skipVal rest)
          in
            case rest1 of
              Comma :: rest2 => parseTopObj rest2 acc'
            | RBrace :: rest2 => (acc', rest2)
            | _ => raise Fail "AnvilStepLib: malformed top-level object in certificate.json"
          end
      | parseTopObj _ _ =
          raise Fail "AnvilStepLib: malformed top-level object in certificate.json"

    fun dedup [] seen = List.rev seen
      | dedup (x :: xs) seen =
          if List.exists (fn y => y = x) seen then dedup xs seen
          else dedup xs (x :: seen)
  in
    fun readTargetNames path =
      case lexJson (readAll path) of
        LBrace :: rest =>
          let val (names, _) = parseTopObj rest []
              val uniq = dedup names []
          in
            if null uniq then raise Fail "AnvilStepLib: no targets found in certificate.json"
            else uniq
          end
      | _ => raise Fail "AnvilStepLib: certificate.json must be a JSON object"
  end;
end;
