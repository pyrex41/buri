open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory
     buriRVFunction021Theory buriInstalled021Theory buriL3Decode021Theory
     buriL3Arity021Theory buriL3Store021Theory buriL3VmRootResources021Theory
     buriLunaVMRootRealloc021Theory buriL3VmRootGrowthArgs021Theory
     buriL3AllocatorEntryDraftTheory buriL3AllocatorGuard021Theory
     buriL3VmRootResourceDiscipline021Theory buriL3VmRootRequestBridge021Theory;
val _ = new_theory "buriL3RootGrowthGuard021";
val _ = numLib.prefer_num();
