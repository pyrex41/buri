open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib integerTheory intLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory buriRVFunction021Theory
     buriInstalled021Theory buriL3Decode021Theory buriL3JalNext021Theory buriL3Arity021Theory
     buriL3RunRaiseEntry021Theory;
val _ = new_theory "buriL3RaiseProtected021";
val _ = numLib.prefer_num();
