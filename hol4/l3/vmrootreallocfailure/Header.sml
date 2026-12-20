open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory
     buriRVFunction021Theory buriInstalled021Theory buriL3Decode021Theory
     buriL3JalNext021Theory buriL3Arity021Theory buriL3VmRootFatalDraftTheory;
val _ = new_theory "buriL3ReallocFailureDraft";
val _ = numLib.prefer_num();
