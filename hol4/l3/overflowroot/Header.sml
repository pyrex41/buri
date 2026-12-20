open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory buriRVFunction021Theory
     buriInstalled021Theory integerTheory intLib
     buriL3RunRaiseEntry021Theory buriL3RaiseProtected021Theory
     buriL3RaiseInstallPacket021Theory buriL3RaiseEmptyCall021Theory
     buriL3RaiseFrame021Theory buriL3RaiseQuiet021Theory buriL3RaiseRoot021Theory;
val _ = new_theory "buriL3OverflowRoot021";
val _ = numLib.prefer_num();
