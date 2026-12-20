open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKTermTheory buriJitKTermBaseTheory buriJitKTermPrimTheory buriJitLowerRelTheory buriJitKTermCompatCloTheory buriJitKTermCompatCtlTheory;
val _ = new_theory "buriJitKTermCompatCall";
val _ = numLib.prefer_num();


val goals = [
("fund_below_down", “!sealed D k j. j <= k ==> fund_below sealed D k ==> fund_below sealed D j”),
 ("MoveRel_MRel", “!sealed j w m0 m. MoveRel sealed j w m0 m ==> MRel sealed j w m0 m”),
 ("next_call_nil", “!sealed rho f ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho (ECall f []); kont := ks; mem := s|> =
   call_named_r (jit_rules_nr sealed) jit_profile f [] ks s”),
 ("AppRel_partial_nil", “!sealed D j w f ks0 ks.
   fund_below sealed D j ==> prim_compat_statement sealed D ==> wf_world w ==>
   KRel sealed D j w ks0 ks ==> AppRel sealed D j w (VPartial f []) (VPartial f []) ks0 ks”),
 ("ERel_call_nil", “!sealed D k w rho0 rho f.
   fund_below sealed D k ==> prim_compat_statement sealed D ==>
   ERel sealed D k w rho0 (ECall f []) rho (ECall f [])”),
 ("ERel_call_cons", “!sealed D k w rho0 rho f a0 rest0 a rest.
   fund_below sealed D k ==> prim_compat_statement sealed D ==>
   (!j w'. j < k ==> wext w w' ==> ERel sealed D j w' rho0 a0 rho a) ==>
   LIST_REL (\b0 b. !j w'. j < k ==> wext w w' ==> ERel sealed D j w' rho0 b0 rho b) rest0 rest ==>
   ERel sealed D k w rho0 (ECall f (a0::rest0)) rho (ECall f (a::rest))”),
 ("compat_call_core", “!sealed D k w rho0 f as0 rho as1.
   fund_below sealed D k ==> prim_compat_statement sealed D ==>
   LIST_REL (\a0 a. !j w'. j < k ==> wext w w' ==> ERel sealed D j w' rho0 a0 rho a) as0 as1 ==>
   ERel sealed D k w rho0 (ECall f as0) rho (ECall f as1)”),
 ("compat_call_lt_pc", “!sealed D. prim_compat_statement sealed D ==>
   !k. fund_below sealed D k ==>
   !g f as0 as1. LIST_REL (KRef sealed D g) as0 as1 ==>
   !w rho0 rho. wf_world w ==> EnvRel_with (VRel sealed D k) w g rho0 rho ==>
   ERel sealed D k w rho0 (ECall f as0) rho (ECall f as1)”),
 ("compat_call_lt", “!sealed D k. fund_below sealed D k ==>
   !g f as0 as1. LIST_REL (KRef sealed D g) as0 as1 ==>
   !w rho0 rho. wf_world w ==> EnvRel_with (VRel sealed D k) w g rho0 rho ==>
   ERel sealed D k w rho0 (ECall f as0) rho (ECall f as1)”),
 ("FvOk_call_args", “!g rho0 rho f args.
   FvOk g rho0 rho (ECall f args) ==> EVERY (FvOk g rho0 rho) args”),
 ("compat_call_refl_lt", “!sealed D k w g rho0 rho f args.
   fund_below sealed D k ==> wf_world w ==> EnvRel_with (VRel sealed D k) w g rho0 rho ==>
   FvOk g rho0 rho (ECall f args) ==> ERel sealed D k w rho0 (ECall f args) rho (ECall f args)”),
 ("compat_call_of_fund", “!sealed D. fund_gen_statement sealed D ==> compat_call_statement sealed D”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitKTermCompatCall.JitKTermCompatCall." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKTermCompatCall.JitKTermCompatCall." goals;
val _ = export_theory();
