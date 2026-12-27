load "AnvilStepLib";
load "AnvilFactorTheory";
load "AnvilMetalTheory";
open HolKernel Parse boolLib bossLib wordsTheory integerTheory integer_wordTheory
     optionTheory buriObservationTheory buriKLSyntaxTheory buriKLValueTheory
     AnvilParseTheory AnvilBaseTheory AnvilStepLib AnvilFactorTheory
     buriShen0ValueTheory buriShen0MemTheory buriShen0HeapTheory
     buriShen0BytecodeTheory buriA64Theory buriShen0EncodeArmTheory
     buriShen0Arm64JitTheory AnvilArm64ValTheory AnvilMetalTheory;

val _ = let
  val theories = [
    "AnvilMetal",
    "AnvilFactor",
    "AnvilBase",
    "AnvilParse",
    "buriKLExamples",
    "AnvilArm64Val",
    "buriShen0Arm64Jit",
    "buriShen0Bytecode",
    "buriShen0Heap",
    "buriShen0Mem",
    "buriShen0Value",
    "buriShen0Parse",
    "buriShen0Core",
    "buriA64",
    "buriShen0EncodeArm"
  ]

  val _ = List.app (fn t => load (t ^ "Theory")) theories

  val _ = List.app (fn thy =>
    if null (DB.axioms thy) then ()
    else raise Fail ("unexpected axioms in " ^ thy)) theories

  val spec = bytes "spec.kl"
  val res = bytes "residual.kl"

  fun checkMetal name expected =
    let
      val th = DB.fetch "AnvilMetal" name
      val ok =
        aconv (concl th) expected
        andalso null (hyp th)
        andalso null (free_vars (concl th))
        andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
        andalso List.all (fn thy => null (DB.axioms thy)) theories
    in
      if ok then (print_thm th; print ("\nPASS " ^ name ^ "\n"))
      else raise Fail ("anvil metal theorem mismatch: " ^ name)
    end

  val exp_fold =
    “∀(h:s0_heap) (st:a64_state) (base:word64) (ret_pc:word64) (x:word64).
       fix_fits x ∧
       fix_fits (5w * x) ∧
       w2i (5w * x) = 5 * w2i x ∧
       st.pc = base ∧
       (base && 3w) = 0w ∧
       st.regs 0w = vfix x ∧
       st.regs 30w = ret_pc ⇒
       ∃st'.
         a64_run_words 8 factor_fold_arm64_words st = SOME st' ∧
         st'.pc = ret_pc ∧
         st'.mem = st.mem ∧
         st'.regs 0w = vfix (5w * x) ∧
         val_rel h (st'.regs 0w) (buriShen0Heap$VNum (buriShen0Heap$NInt (5 * w2i x))) ∧
         run1 ^spec "factor-fold" (w2i x) =
           SOME (VDone [] (Normal (buriKLValue$VNum (buriKLSyntax$NInt (5 * w2i x))))) ∧
         run1 ^res "factor-fold" (w2i x) = run1 ^spec "factor-fold" (w2i x)”

  val exp_expr =
    “∀(h:s0_heap) (st:a64_state) (base:word64) (ret_pc:word64) (a b c:word64).
       fix_fits a ∧
       fix_fits b ∧
       fix_fits c ∧
       fix_fits (b + c) ∧
       fix_fits (a * (b + c)) ∧
       w2i (a * (b + c)) = w2i a * (w2i b + w2i c) ∧
       st.pc = base ∧
       (base && 3w) = 0w ∧
       st.regs 0w = vfix a ∧
       st.regs 1w = vfix b ∧
       st.regs 2w = vfix c ∧
       st.regs 30w = ret_pc ⇒
       ∃st'.
         a64_run_words 8 factor_expr_arm64_words st = SOME st' ∧
         st'.pc = ret_pc ∧
         st'.mem = st.mem ∧
         st'.regs 0w = vfix (a * (b + c)) ∧
         val_rel h (st'.regs 0w)
           (buriShen0Heap$VNum (buriShen0Heap$NInt (w2i a * (w2i b + w2i c)))) ∧
         run3 ^spec "factor-expr" (w2i a) (w2i b) (w2i c) =
           SOME (VDone [] (Normal (buriKLValue$VNum (buriKLSyntax$NInt (w2i a * (w2i b + w2i c)))))) ∧
         run3 ^res "factor-expr" (w2i a) (w2i b) (w2i c) =
           run3 ^spec "factor-expr" (w2i a) (w2i b) (w2i c)”

  val _ = checkMetal "anvil_metal_factor_fold" exp_fold
  val _ = checkMetal "anvil_metal_factor_expr" exp_expr
in
  print "ANVIL_METAL_OK\n"
end;
