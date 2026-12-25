load "stringSyntax";
load "AnvilFactorTheory";
open HolKernel Parse boolLib bossLib AnvilFactorTheory buriObservationTheory
  buriKLSyntaxTheory buriKLValueTheory integerTheory optionTheory AnvilParseTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn path
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val spec = bytes "spec.kl"
  val res = bytes "residual.kl"
  fun hasDef nm =
    let
      val nmTm = stringSyntax.fromMLstring nm
      val th = EVAL “OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef ^nmTm)”
    in
      optionSyntax.is_some (rhs (concl th))
    end
  fun checkTarget (nm, thmName, arity) =
    if not (hasDef nm) then false else
    let
      val nmTm = stringSyntax.fromMLstring nm
      val th = DB.fetch "AnvilFactor" thmName
      val expected =
        if arity = 1 then
          “∀x. (case run1 ^spec ^nmTm x of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
               run1 ^res ^nmTm x = run1 ^spec ^nmTm x”
        else
          “∀a b c. (case run3 ^spec ^nmTm a b c of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
                   run3 ^res ^nmTm a b c = run3 ^spec ^nmTm a b c”
      val _ = if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
                 andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
                 andalso null (DB.axioms "AnvilFactor") andalso null (DB.axioms "AnvilParse")
                 andalso null (DB.axioms "buriKLExamples")
              then () else raise Fail "anvil factor theorem mismatch"
    in
      print_thm th;
      print ("\nPASS " ^ thmName ^ "\n");
      true
    end
  val results = map checkTarget
    [("factor-expr", "anvil_factor_expr", 3),
     ("factor-comm", "anvil_factor_comm", 3),
     ("factor-fold", "anvil_factor_fold", 1)]
in
  if List.exists (fn b => b) results then ()
  else raise Fail "no anvil factor targets found in spec.kl"
end;
