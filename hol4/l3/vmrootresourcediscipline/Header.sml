open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory
     buriRVFunction021Theory buriInstalled021Theory buriL3Decode021Theory
     buriL3JalNext021Theory buriL3Arity021Theory
     buriL3VmRootResources021Theory buriLunaVMRootRealloc021Theory;
val _ = new_theory "buriL3VmRootResourceDiscipline021";
val _ = numLib.prefer_num();

Definition vmRootResourceInvariant021_def:
 vmRootResourceInvariant021 floor count cap <=>
   floor <= count /\ count <= cap /\ cap < 2 ** 60
End

Definition vmRootAllocationRequest021_def:
 vmRootAllocationRequest021 cap = 16 * cap
End

Definition vmRootAllocatorRequestBound021_def:
 vmRootAllocatorRequestBound021 request <=> request < 2 ** 63
End
