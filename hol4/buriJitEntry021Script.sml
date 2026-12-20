open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib listTheory optionTheory integerTheory
     buriJitBytecodeTheory buriJitMachineTheory buriJitRunTheory;
val _ = new_theory "buriJitEntry021";

(* Source model of the local guard only. Assume successful reads of
   the tagged value, header and code arity. The branch target must exist.
   Nothing here interprets the C emitter or its emitted instructions. *)
Definition fallthrough021_def:
 fallthrough021 (v:word64) (header:word64) (arity:word64) (n:word64) <=>
   (v && 7w) = 5w /\
   (header = ((n << 8) || 63w) \/
    ((header && 255w) = 55w /\ (arity = n \/ arity >>> 32 = n)))
End

(* A concrete pre-step state of the historical bytecode model.
   The instruction after label 7 differs from the fallthrough instruction.
   No claim of reachability from a Shen source program. *)
Definition historical_state_def:
 historical_state =
   let body = [IJumpUnlessEntry 2 2 7; IReturn (OConst 0);
               ILabel 7; IReturn (OConst 1)] in
   let caller = Code VNil 1 NONE 3 [VNil;VNil] body [] VNil in
   let callee = Code VNil 2 NONE 4 [VNil] [IReturn (OConst 0)] [] VNil in
   empty_machine with <|m_stack := swrite empty_machine 2 (VClo XH);
                       m_heap := tset XH (OClo callee []) Leaf;
                       m_next := XO XH; m_code := caller; m_rest := body|>
End

val cases = [
 ("ordinary_arity_delta", “(case buriJitRun$next (Env (λ_. F) (λ_. F) (λ_. 0)) Leaf historical_state of
       MTau m => m.m_rest = [IReturn (OConst 1)] | _ => F) /\
     fallthrough021 0x1005w 55w 2w 2w”),
 ("alternate", “fallthrough021 0x1005w 55w 0x200000001w 2w”),
 ("packed_not_low_half", “~fallthrough021 0x1005w 55w 0x200000001w 1w”),
 ("zero_high_half", “fallthrough021 0x1005w 55w 2w 0w”),
 ("foreign", “fallthrough021 0x1005w 575w 0w 2w”),
 ("foreign_wrong_count", “~fallthrough021 0x1005w 575w 0w 3w”),
 ("non_proc", “~fallthrough021 1w 55w 2w 2w”)
];
val _ = List.app (fn (id,tm) =>
 let val th = EVAL tm in
   if null (hyp th) andalso aconv (lhs (concl th)) tm andalso
      aconv (rhs (concl th)) T then print ("BURI_ENTRY_GROUND " ^ id ^ "\n")
   else (print_thm th; raise Fail id)
 end) cases;
val _ = export_theory();
