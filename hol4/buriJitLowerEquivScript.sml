(* JitLowerEquiv.v has only a bytecode module alias and 147 parsing
   abbreviations. Each spelling is unchanged in the target module.
   Use the original modules directly, including their open obligations.
   Generated Rocq induction schemes are not HOL4 proof evidence. *)
open HolKernel Parse boolLib bossLib
     buriJitBytecodeTheory buriJitKRefTheory
     buriJitKRefGroundTheory buriJitKRefComposeTheory;
val _ = new_theory "buriJitLowerEquiv";
val _ = export_theory();
