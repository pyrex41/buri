load "AnvilStepLib";
load "AnvilGenericTheory";
load "intSyntax";
open HolKernel Parse boolLib bossLib AnvilGenericTheory buriObservationTheory
  buriKLSyntaxTheory buriKLValueTheory integerTheory optionTheory
  AnvilParseTheory AnvilBaseTheory AnvilStepLib;

val _ = let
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
      val eq_tm = “runGen 2000 ^res ^nmTm ^argsTm = runGen 2000 ^spec ^nmTm ^argsTm”
      val val_tm = mk_exists (v, “runGen 2000 ^spec ^nmTm ^argsTm = SOME (VDone [] (Normal (VNum (NInt ^v))))”)
    in
      list_mk_forall (vars, mk_conj (eq_tm, val_tm))
    end

  val targets = readTargetNames (if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then "cert.kl" else "certificate.json")

  fun checkTargets [] _ = ()
    | checkTargets (nm :: rest) idx =
        let
          val sa = defArity spec_ds_tm nm
          val ra = defArity res_ds_tm nm
          val _ = if sa = ra andalso sa >= 0 andalso sa <= 6 then ()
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
