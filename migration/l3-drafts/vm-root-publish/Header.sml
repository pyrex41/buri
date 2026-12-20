open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory
     buriRVFunction021Theory buriInstalled021Theory buriL3Decode021Theory
     buriL3JalNext021Theory buriL3Arity021Theory buriL3Store021Theory;
val _ = new_theory "buriL3VmRootPublish021";
val _ = numLib.prefer_num();
(* raise_with + 0x28..0x33: pass VM and address of saved exception to vm_root. *)
