open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     int_bitwiseTheory comparisonTheory stringTheory optionTheory
     buriJitFloatTheory buriJitMachineTheory buriJitEqualityTheory buriJitMemoryTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriKLParseTheory
     buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitDisplayTheory buriJitPrimitivesTheory buriJitProfileTheory buriJitLowerRelTheory
     sumTheory buriJitBytecodeTheory buriJitRunTheory buriJitLowerKontTheory
     buriJitLowerStableTheory buriJitLowerPrimTheory buriJitLowerStepTheory;
val _ = new_theory "buriJitLowerThm";

Inductive TN:
 (!E pt m. TN E pt 0 m m) /\
 (!E pt n m m1 m2. TS E pt m m1 /\ TN E pt n m1 m2 ==>
   TN E pt (SUC n) m m2)
End

Inductive Ends:
 (!E pt sealed s c m1 v v' m2.
   Sstar sealed c <|ctl := Ret v; kont := []; mem := s|> /\
   buriJitRun$next E pt m1 = buriJitMachine$MFinal (FReturn v') m2 /\ VR v v' ==>
   Ends E pt sealed s c m1) /\
 (!E pt sealed s c m1 x l msg tv m2.
   Sstar sealed c <|ctl := Throw x; kont := []; mem := s|> /\
   buriJitRun$next E pt m1 = buriJitMachine$MFinal (FError (buriJitMachine$VExn l)) m2 /\
   tget l m2.m_heap = SOME (OExn msg tv) /\ exn_ok x msg ==>
   Ends E pt sealed s c m1)
End

Definition entered_def:
 entered m c args <=>
   m.m_code = c /\ m.m_rest = code_ins c /\ m.m_conts = [] /\
   ArgsAt m.m_stack (m.m_fp + 2) args
End

val goals = [
 ("Ends_final", ``!E pt sealed s c m1. Ends E pt sealed s c m1 ==>
   ?outcome m2. buriJitRun$next E pt m1 = buriJitMachine$MFinal outcome m2``),
 ("TStar_TN", ``!E pt a b. TStar E pt a b ==> ?n. TN E pt n a b``),
 ("preservation", ``!E pt sealed n s c m. MS s c m ==>
   (?c' m' k. Sstar sealed c c' /\ TN E pt k m m' /\ n <= k /\ MS s c' m') \/
   (?m1. Ends E pt sealed s c m1 /\ TStar E pt m m1)``),
 ("related_progress", ``!E pt sealed s c m. MS s c m ==>
   (?m'. TPlus E pt m m') \/
   (?m1. Ends E pt sealed s c m1 /\ TStar E pt m m1) \/
   (?c'. Sstar sealed c c' /\ msr c' < msr c /\ MS s c' m)``),
 ("call_preservation", ``!E pt sealed s m c ps b args n.
   Com s m ==> CompFn c ps b ==> LENGTH ps = LENGTH args ==> entered m c args ==>
   let c0 = <|ctl := Eval (ZIP (ps,args)) b; kont := []; mem := s|> in
   (?c' m' k. Sstar sealed c0 c' /\ TN E pt k m m' /\ n <= k /\ MS s c' m') \/
   (?m1. Ends E pt sealed s c0 m1 /\ TStar E pt m m1)``)

];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitLowerThm.JitLowerThm." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitLowerThm.JitLowerThm." goals;
val _ = export_theory();
