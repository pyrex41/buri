open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     listTheory optionTheory riscvTheory buriRVEntryStepTheory
     buriRVFunction021Theory buriInstalled021Theory;
val _ = new_theory "buriL3VmRootZeroInit021";
val _ = numLib.prefer_num();

(* Source layout in the locked RV64 vm.h: croots at 312, ncroots at 320,
   croots_cap at 328. A zero prefix of length at least 336 covers all three. *)
Definition vmRootInitNoWrap021_def:
 vmRootInitNoWrap021 (vm:word64) <=> w2n vm + 336 <= 2 ** 64
End

Definition vmRootInitZeroBytes021_def:
 vmRootInitZeroBytes021 (m:word64 -> word8 option) (vm:word64) <=>
   vmRootInitNoWrap021 vm /\
   (!i:num . i < 24 ==> m (vm + n2w (312 + i)) = SOME 0w)
End

(* This is the assumed effect of a memset covering the fixed fields. It does
   not model or establish execution of the heap.c instruction. *)
Definition vmRootInitZeroPrefix021_def:
 vmRootInitZeroPrefix021 (m:word64 -> word8 option) (vm:word64) (len:num) <=>
   336 <= len /\ w2n vm + len <= 2 ** 64 /\
   (!i:num . i < len ==> m (vm + n2w i) = SOME 0w)
End
