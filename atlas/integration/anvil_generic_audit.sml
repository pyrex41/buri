load "AnvilStepLib";
load "AnvilGenericTheory";
load "intSyntax";
open HolKernel Parse boolLib bossLib AnvilGenericTheory buriObservationTheory
  buriKLSyntaxTheory buriKLValueTheory integerTheory optionTheory
  AnvilParseTheory AnvilBaseTheory AnvilStepLib;

val _ = let
  datatype jtok = LBrace | RBrace | LBrack | RBrack | Colon | Comma
                | JStr of string | Other

  fun readAll path =
    let
      val ins = TextIO.openIn path
      val txt = TextIO.inputAll ins
      val _ = TextIO.closeIn ins
    in txt end

  fun lexJson s =
    let
      val n = String.size s
      fun isWs c = c = #" " orelse c = #"\t" orelse c = #"\r" orelse c = #"\n"
      fun isDelim c =
        isWs c orelse c = #"{" orelse c = #"}" orelse c = #"[" orelse
        c = #"]" orelse c = #":" orelse c = #"," orelse c = #"\""
      fun scanStr i acc =
        if i >= n then raise Fail "anvil generic audit: unterminated JSON string"
        else
          let val c = String.sub (s, i) in
            if c = #"\"" then (String.implode (List.rev acc), i + 1)
            else if c = #"\\" then
              if i + 1 >= n then raise Fail "anvil generic audit: trailing backslash in JSON string"
              else
                let
                  val e = String.sub (s, i + 1)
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

  fun skipVal [] = raise Fail "anvil generic audit: unexpected EOF in JSON value"
    | skipVal (LBrace :: rest) = skipObj rest
    | skipVal (LBrack :: rest) = skipArr rest
    | skipVal (_ :: rest) = rest
  and skipObj (RBrace :: rest) = rest
    | skipObj (JStr _ :: Colon :: rest) =
        (case skipVal rest of
           Comma :: rest' => skipObj rest'
         | RBrace :: rest' => rest'
         | _ => raise Fail "anvil generic audit: malformed JSON object")
    | skipObj _ = raise Fail "anvil generic audit: malformed JSON object"
  and skipArr (RBrack :: rest) = rest
    | skipArr rest =
        (case skipVal rest of
           Comma :: rest' => skipArr rest'
         | RBrack :: rest' => rest'
         | _ => raise Fail "anvil generic audit: malformed JSON array")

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
          | _ => raise Fail "anvil generic audit: malformed target object in certificate.json"
        end
    | parseTargetObj _ _ =
        raise Fail "anvil generic audit: malformed target object in certificate.json"

  fun parseTargetsArr (RBrack :: rest) acc = (List.rev acc, rest)
    | parseTargetsArr (LBrace :: rest) acc =
        let
          val (fnOpt, rest1) = parseTargetObj rest NONE
          val acc' = case fnOpt of SOME nm => nm :: acc | NONE => acc
        in
          case rest1 of
            Comma :: rest2 => parseTargetsArr rest2 acc'
          | RBrack :: rest2 => (List.rev acc', rest2)
          | _ => raise Fail "anvil generic audit: malformed targets array in certificate.json"
        end
    | parseTargetsArr _ _ =
        raise Fail "anvil generic audit: malformed targets array in certificate.json"

  fun parseTopObj (RBrace :: rest) acc = (acc, rest)
    | parseTopObj (JStr k :: Colon :: rest) acc =
        let
          val (acc', rest1) =
            if k = "targets" then
              (case rest of
                 LBrack :: rest' =>
                   let val (names, rest'') = parseTargetsArr rest' [] in (names, rest'') end
               | _ => raise Fail "anvil generic audit: targets field must be a JSON array")
            else (acc, skipVal rest)
        in
          case rest1 of
            Comma :: rest2 => parseTopObj rest2 acc'
          | RBrace :: rest2 => (acc', rest2)
          | _ => raise Fail "anvil generic audit: malformed top-level object in certificate.json"
        end
    | parseTopObj _ _ =
        raise Fail "anvil generic audit: malformed top-level object in certificate.json"

  fun dedup [] seen = List.rev seen
    | dedup (x :: xs) seen =
        if List.exists (fn y => y = x) seen then dedup xs seen
        else dedup xs (x :: seen)

  fun readTargetNames path =
    case lexJson (readAll path) of
      LBrace :: rest =>
        let val (names, _) = parseTopObj rest []
            val uniq = dedup names []
        in
          if null uniq then raise Fail "anvil generic audit: no targets found in certificate.json"
          else uniq
        end
    | _ => raise Fail "anvil generic audit: certificate.json must be a JSON object"

  val spec = bytes "spec.kl"
  val res = bytes "residual.kl"
  val spec_parse_th = EVAL “OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN”
  val res_parse_th = EVAL “OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN”
  val spec_ds_tm =
    case total (optionSyntax.dest_some o rhs o concl) spec_parse_th of
      SOME tm => tm
    | NONE => raise Fail "anvil generic theorem mismatch"
  val res_ds_tm =
    case total (optionSyntax.dest_some o rhs o concl) res_parse_th of
      SOME tm => tm
    | NONE => raise Fail "anvil generic theorem mismatch"

  fun defArity dsTm nm =
    let
      val nmTm = stringSyntax.fromMLstring nm
      val th = EVAL “findDef ^nmTm ^dsTm”
    in
      case total (optionSyntax.dest_some o rhs o concl) th of
        NONE => raise Fail "anvil generic theorem mismatch"
      | SOME defTm =>
          let
            val (psTm, _) = pairSyntax.dest_pair (snd (pairSyntax.dest_pair defTm))
          in
            length (fst (listSyntax.dest_list psTm))
          end
    end

  fun mkTargetGoal nm arity =
    let
      val nmTm = stringSyntax.fromMLstring nm
      val vars = List.tabulate (arity, fn i => mk_var ("x" ^ Int.toString i, intSyntax.int_ty))
      val argsTm = listSyntax.mk_list (vars, intSyntax.int_ty)
      val v = mk_var ("v", intSyntax.int_ty)
      val eq_tm = “runGen 120 ^res ^nmTm ^argsTm = runGen 120 ^spec ^nmTm ^argsTm”
      val val_tm = mk_exists (v, “runGen 120 ^spec ^nmTm ^argsTm = SOME (VDone [] (Normal (VNum (NInt ^v))))”)
    in
      list_mk_forall (vars, mk_conj (eq_tm, val_tm))
    end

  val targets = readTargetNames "certificate.json"

  fun checkTargets [] _ = ()
    | checkTargets (nm :: rest) idx =
        let
          val sa = defArity spec_ds_tm nm
          val ra = defArity res_ds_tm nm
          val _ = if sa = ra andalso sa >= 0 andalso sa <= 4 then ()
                  else raise Fail "anvil generic theorem mismatch"
          val thmName = "anvil_generic_" ^ Int.toString idx
          val th = DB.fetch "AnvilGeneric" thmName
          val expected = mkTargetGoal nm sa
          val _ = if clean_thm "AnvilGeneric" th expected
                  then () else raise Fail "anvil generic theorem mismatch"
        in
          print_thm th;
          print ("\nPASS anvil_generic " ^ nm ^ "\n");
          checkTargets rest (idx + 1)
        end

  val _ = checkTargets targets 0

  fun mkHopConj certBytes nm =
    let
      val nmTm = stringSyntax.fromMLstring nm
    in
      “∃d_s d_r hs.
         OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef ^nmTm) = SOME d_s ∧
         OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef ^nmTm) = SOME d_r ∧
         parseTargetHops ^nmTm ^certBytes = SOME hs ∧
         hopsEndpoints d_s d_r hs”
    end

  val _ =
    if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
      let
        val certBytes = bytes "cert.kl"
        val hth = DB.fetch "AnvilGeneric" "anvil_generic_hops_ok"
        val hexp = list_mk_conj (map (mkHopConj certBytes) targets)
      in
        if clean_thm "AnvilGeneric" hth hexp
        then () else raise Fail "anvil generic hops theorem mismatch"
      end
    else ()
in
  ()
end;
