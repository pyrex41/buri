open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory
     buriRVFunction021Theory buriInstalled021Theory
     buriL3VmRootResourceDiscipline021Theory;
val _ = new_theory "buriL3VmRootRequestBridge021";
val _ = numLib.prefer_num();

(* Arithmetic abstraction of the received RV64 request. This predicate does
   not define or certify the actual musl guard implementation. *)
Definition vmRootRequestGuardArithmetic021_def:
 vmRootRequestGuardArithmetic021 (request:word64) <=>
   w2n request < 2 ** 63 - 4097
End
