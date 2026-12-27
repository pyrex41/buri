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

  (* S-expression reader for extracting target names from cert.kl (cert-v3/v2/v1),
     with a minimal fallback for legacy certificate.json-only bundles. *)
  local
    datatype sexp = SAtom of string | SStr of string | SList of sexp list

    fun readAll path =
      let
        val ins = TextIO.openIn path
        val txt = TextIO.inputAll ins
        val _ = TextIO.closeIn ins
      in txt end

    fun isWs c = c = #" " orelse c = #"\t" orelse c = #"\r" orelse c = #"\n"

    fun parseSexp s =
      let
        val n = String.size s
        fun scanStr i acc =
          if i >= n then raise Fail "AnvilStepLib: unterminated string in cert.kl"
          else
            let val c = String.sub (s, i) in
              if c = #"\"" then (String.implode (List.rev acc), i + 1)
              else scanStr (i + 1) (c :: acc)
            end
        fun scanAtom i =
          if i >= n then i
          else
            let val c = String.sub (s, i) in
              if isWs c orelse c = #"(" orelse c = #")" orelse c = #"\"" then i
              else if c = #"[" orelse c = #"]" then
                raise Fail "AnvilStepLib: unexpected Shen bracket in cert.kl"
              else scanAtom (i + 1)
            end
        fun parseList i acc =
          if i >= n then raise Fail "AnvilStepLib: unbalanced '(' in cert.kl"
          else
            let val c = String.sub (s, i) in
              if isWs c then parseList (i + 1) acc
              else if c = #")" then (SList (List.rev acc), i + 1)
              else
                let val (item, j) = parseOne i in
                  parseList j (item :: acc)
                end
            end
        and parseOne i =
          if i >= n then raise Fail "AnvilStepLib: unexpected EOF in cert.kl"
          else
            let val c = String.sub (s, i) in
              if isWs c then parseOne (i + 1)
              else if c = #"(" then parseList (i + 1) []
              else if c = #")" then raise Fail "AnvilStepLib: unexpected ')' in cert.kl"
              else if c = #"[" orelse c = #"]" then
                raise Fail "AnvilStepLib: unexpected Shen bracket in cert.kl"
              else if c = #"\"" then
                let val (str, j) = scanStr (i + 1) [] in (SStr str, j) end
              else
                let val j = scanAtom i in
                  (SAtom (String.substring (s, i, j - i)), j)
                end
            end
        fun parseAll i acc =
          if i >= n then List.rev acc
          else if isWs (String.sub (s, i)) then parseAll (i + 1) acc
          else
            let val (form, j) = parseOne i in
              parseAll j (form :: acc)
            end
      in parseAll 0 [] end

    fun collectTargetsFromItems [] acc = List.rev acc
      | collectTargetsFromItems (SList (SAtom "target" :: SAtom nm :: _) :: rest) acc =
          collectTargetsFromItems rest (nm :: acc)
      | collectTargetsFromItems (_ :: rest) acc =
          collectTargetsFromItems rest acc

    fun extractCertTargets s =
      case parseSexp s of
        [SList (SAtom "cert-v3" :: sections)] =>
          let
            fun findTargets [] = raise Fail "AnvilStepLib: cert-v3 missing (targets ...) section"
              | findTargets (SList (SAtom "targets" :: items) :: _) =
                  collectTargetsFromItems items []
              | findTargets (_ :: rest) = findTargets rest
          in
            ("cert-v3", findTargets sections)
          end
      | [SList (SAtom hdr :: items)] =>
          if hdr = "cert-v2" orelse hdr = "cert-v1" then
            (hdr, collectTargetsFromItems items [])
          else raise Fail ("AnvilStepLib: unsupported cert.kl header: " ^ hdr)
      | _ => raise Fail "AnvilStepLib: cert.kl must contain a single (cert-v3/v2/v1 ...) form"

    (* Minimal fallback scanner for legacy certificate.json-only bundles. *)
    fun readJsonTargets s =
      let
        val n = String.size s
        fun skipWs i = if i < n andalso isWs (String.sub (s, i)) then skipWs (i + 1) else i
        fun scanJStr i acc =
          if i >= n then raise Fail "AnvilStepLib: unterminated JSON string"
          else
            let val c = String.sub (s, i) in
              if c = #"\"" then (String.implode (List.rev acc), i + 1)
              else if c = #"\\" andalso i + 1 < n then
                scanJStr (i + 2) (String.sub (s, i + 1) :: acc)
              else scanJStr (i + 1) (c :: acc)
            end
        fun skipJVal i =
          let val j = skipWs i in
            if j >= n then raise Fail "AnvilStepLib: unexpected EOF in JSON"
            else
              let val c = String.sub (s, j) in
                if c = #"\"" then #2 (scanJStr (j + 1) [])
                else if c = #"{" then skipBalanced (j + 1) 1 #"{" #"}"
                else if c = #"[" then skipBalanced (j + 1) 1 #"[" #"]"
                else skipAtom j
              end
          end
        and skipBalanced i 0 _ _ = i
          | skipBalanced i d openC closeC =
              if i >= n then raise Fail "AnvilStepLib: unbalanced delimiter in JSON"
              else
                let val c = String.sub (s, i) in
                  if c = #"\"" then skipBalanced (#2 (scanJStr (i + 1) [])) d openC closeC
                  else if c = openC then skipBalanced (i + 1) (d + 1) openC closeC
                  else if c = closeC then skipBalanced (i + 1) (d - 1) openC closeC
                  else skipBalanced (i + 1) d openC closeC
                end
        and skipAtom i =
          if i >= n then i
          else
            let val c = String.sub (s, i) in
              if isWs c orelse c = #"," orelse c = #"}" orelse c = #"]" then i
              else skipAtom (i + 1)
            end
        fun scanObjForFn i fnOpt =
          let val j = skipWs i in
            if j >= n then raise Fail "AnvilStepLib: malformed target object in certificate.json"
            else if String.sub (s, j) = #"}" then (fnOpt, j + 1)
            else if String.sub (s, j) = #"," then scanObjForFn (j + 1) fnOpt
            else if String.sub (s, j) = #"\"" then
              let
                val (k, kEnd) = scanJStr (j + 1) []
                val cPos = skipWs kEnd
                val _ = if cPos < n andalso String.sub (s, cPos) = #":" then ()
                        else raise Fail "AnvilStepLib: expected ':' in certificate.json"
                val vPos = skipWs (cPos + 1)
              in
                if k = "fn" andalso vPos < n andalso String.sub (s, vPos) = #"\"" then
                  let val (v, vEnd) = scanJStr (vPos + 1) [] in
                    scanObjForFn vEnd (SOME v)
                  end
                else scanObjForFn (skipJVal vPos) fnOpt
              end
            else raise Fail "AnvilStepLib: malformed target object in certificate.json"
          end
        fun scanArr i acc =
          let val j = skipWs i in
            if j >= n then raise Fail "AnvilStepLib: malformed targets array in certificate.json"
            else if String.sub (s, j) = #"]" then List.rev acc
            else if String.sub (s, j) = #"," then scanArr (j + 1) acc
            else if String.sub (s, j) = #"{" then
              let
                val (fnOpt, nextPos) = scanObjForFn (j + 1) NONE
                val acc' = case fnOpt of SOME nm => nm :: acc | NONE => acc
              in scanArr nextPos acc' end
            else raise Fail "AnvilStepLib: malformed targets array in certificate.json"
          end
        fun findTargetsKey i =
          let val j = skipWs i in
            if j >= n orelse String.sub (s, j) = #"}" then []
            else if String.sub (s, j) = #"," then findTargetsKey (j + 1)
            else if String.sub (s, j) = #"\"" then
              let
                val (k, kEnd) = scanJStr (j + 1) []
                val cPos = skipWs kEnd
                val _ = if cPos < n andalso String.sub (s, cPos) = #":" then ()
                        else raise Fail "AnvilStepLib: expected ':' in certificate.json"
                val vPos = skipWs (cPos + 1)
              in
                if k = "targets" andalso vPos < n andalso String.sub (s, vPos) = #"[" then
                  scanArr (vPos + 1) []
                else findTargetsKey (skipJVal vPos)
              end
            else raise Fail "AnvilStepLib: certificate.json must be a JSON object"
          end
        val start = skipWs 0
      in
        if start < n andalso String.sub (s, start) = #"{" then findTargetsKey (start + 1)
        else raise Fail "AnvilStepLib: certificate.json must be a JSON object"
      end

    fun dedup [] seen = List.rev seen
      | dedup (x :: xs) seen =
          if List.exists (fn y => y = x) seen then dedup xs seen
          else dedup xs (x :: seen)

    fun siblingCertKl path =
      let val dir = OS.Path.dir path in
        if dir = "" then "cert.kl" else OS.Path.joinDirFile {dir = dir, file = "cert.kl"}
      end
  in
    fun readTargetNames path =
      let
        val file = OS.Path.file path
        val isJson = file = "certificate.json"
        val certPath = if isJson then siblingCertKl path else path
        val hasCert = OS.FileSys.access (certPath, [OS.FileSys.A_READ])
        val names =
          if not isJson then
            #2 (extractCertTargets (readAll path))
          else if hasCert then
            let val (hdr, cnames) = extractCertTargets (readAll certPath) in
              if hdr = "cert-v3" orelse not (null cnames) then cnames
              else if OS.FileSys.access (path, [OS.FileSys.A_READ]) then
                readJsonTargets (readAll path)
              else cnames
            end
          else if OS.FileSys.access (path, [OS.FileSys.A_READ]) then
            readJsonTargets (readAll path)
          else raise Fail ("AnvilStepLib: neither cert.kl nor certificate.json found for " ^ path)
        val uniq = dedup names []
      in
        if null uniq then raise Fail "AnvilStepLib: no targets found in cert.kl"
        else uniq
      end
  end;
end;
