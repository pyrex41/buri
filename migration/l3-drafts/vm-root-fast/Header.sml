open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory
     buriRVFunction021Theory buriInstalled021Theory buriL3Decode021Theory
     buriL3JalNext021Theory buriL3Arity021Theory buriL3Store021Theory
     buriL3VMRootPrefix021Theory buriL3VmRootPublish021Theory
     buriL3VmRootImage021Theory buriL3VMRootReturn021Theory
     buriL3VmRootNullDraftTheory buriLunaVMRootRealloc021Theory;
val _ = new_theory "buriL3VMRootFast021";
val _ = numLib.prefer_num();
