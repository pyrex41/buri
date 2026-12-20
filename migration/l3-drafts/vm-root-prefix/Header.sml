open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory
     buriRVFunction021Theory buriInstalled021Theory buriL3Decode021Theory
     buriL3JalNext021Theory buriL3Arity021Theory buriL3Store021Theory
     buriL3VMRootFrame021Theory buriL3VMRootFields021Theory
     buriL3RunVmRootCapacity021Theory;
val _ = new_theory "buriL3VMRootPrefix021";
val _ = numLib.prefer_num();
