open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKRefTheory buriJitKRefBaseTheory buriJitKRefPrimTheory buriJitLowerRelTheory buriJitKRefCompatCloTheory buriJitKRefCompatCtlTheory buriJitKRefFvTheory buriJitKRefCompatCallTheory;
val _ = new_theory "buriJitKRefFund";
val _ = numLib.prefer_num();


val goals = [
("fund_below_le", “!sealed D k j. j <= k ==> fund_below sealed D k ==> fund_below sealed D j”),
 ("ERel_lit", “!sealed D k w rho0 rho e v. buriJitLowerRel$lit_val e = SOME v ==>
    ERel sealed D k w rho0 e rho e”),
 ("ERel_var", “!sealed D k w g rho0 rho x.
    EnvRel_with (VRel sealed D k) w g rho0 rho ==> fv_scope g rho0 rho (EVar x) ==>
    ERel sealed D k w rho0 (EVar x) rho (EVar x)”),
 ("body_at", “!sealed D k w g rho0 rho x b.
    fund_below sealed D k ==>
    (!w0 g0 rho1 rho2. wf_world w0 ==> EnvRel_with (VRel sealed D k) w0 g0 rho1 rho2 ==>
       fv_scope g0 rho1 rho2 b ==> ERel sealed D k w0 rho1 b rho2 b) ==>
    EnvRel_with (VRel sealed D k) w g rho0 rho ==>
    (!v0 v. fv_scope (x::g) ((x,v0)::rho0) ((x,v)::rho) b) ==>
    !j w' v0 v. j <= k ==> wext w w' ==> VRel sealed D j w' v0 v ==>
       ERel sealed D j w' ((x,v0)::rho0) b ((x,v)::rho) b”),
 ("fund_step", “!sealed D. D_wf sealed D ==> !k. fund_below sealed D k ==> fund_at sealed D k”),
 ("fund_gen", “!sealed D. fund_gen_statement sealed D”),
 ("fund_at_all", “!sealed D. D_wf sealed D ==> !k. fund_at sealed D k”),
 ("name_dec", “!a b. (buriKLSyntax$text_eqb a b ==> a = b) /\
                      (~buriKLSyntax$text_eqb a b ==> a <> b)”),
("EnvRelAll_scope", “!sealed D k w rho0 rho.
    EnvRelAll sealed D k w rho0 rho ==>
    EnvRel_with (VRel sealed D k) w (MAP FST rho0) rho0 rho /\
    (!y. ~MEM y (MAP FST rho0) ==> lookup y rho0 = NONE /\ lookup y rho = NONE)”),
 ("fundamental", “!sealed D. fundamental_statement sealed D”),
 ("KRef_refl", “!sealed D. KRef_refl_statement sealed D”),
 ("compat_trap", “!sealed D. compat_trap_statement sealed D”),
 ("compat_app", “!sealed D. compat_app_statement sealed D”),
 ("compat_call", “!sealed D. compat_call_statement sealed D”),
 ("store_refl", “!sealed D. store_refl_statement sealed D”),
 ("adequacy", “!sealed D. adequacy_statement sealed D”),
("call_preservation_src", ``!sealed D E pt.
   buriJitKRef$call_preservation_src_statement sealed D E pt``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitKRefFund.JitKRefFund." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKRefFund.JitKRefFund." goals;
val _ = export_theory();
