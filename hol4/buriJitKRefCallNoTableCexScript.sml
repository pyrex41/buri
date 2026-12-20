open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKRefTheory buriJitKRefBaseTheory buriJitKRefCompatCloTheory;
val _ = new_theory "buriJitKRefCallNoTableCex";
val _ = numLib.prefer_num();

Definition SRel_nt_def:
 SRel_nt sealed defs k w s0 s <=>
   wf_world w /\ StoreHas defs s0 /\ StoreHas defs s /\ T /\
   LIST_REL (\p0 p. FST p0 = FST p /\ VRel sealed defs k w (SND p0) (SND p)) s0.gvals s.gvals /\
   (!l0 l. MEM (l0,l) w ==>
     l0 < LENGTH s0.heap /\ l < LENGTH s.heap /\
     LIST_REL (VRel sealed defs k w) (EL l0 s0.heap) (EL l s.heap))
End

Definition call_rel_nt_statement_def:
 call_rel_nt_statement sealed D <=>
   !j w g vs0 vs ks0 ks s0 s.
    fund_below sealed D (SUC j) ==> prim_compat_statement sealed D ==>
    buriJitKRef$KRel sealed D j w ks0 ks ==> AppAll sealed D j w ks0 ks ==>
    LIST_REL (VRel sealed D j w) vs0 vs ==> SRel_nt sealed D j w s0 s ==>
    MoveRel sealed j w (call_named_r (jit_rules sealed) jit_profile g vs0 ks0 s0)
                       (call_named_r (jit_rules sealed) jit_profile g vs ks s)
End

Definition cx_g_def:
 cx_g = buriKLSyntax$of_string "f"
End

Definition cx_s0_def:
 cx_s0 = <| heap := []; gvals := []; gfuns := [] |>
End

Definition cx_s_def:
 cx_s = <| heap := []; gvals := []; gfuns := [(cx_g,FUser [] (ENum (NInt 1)))] |>
End

Definition cx_c0_def:
 cx_c0 = <| ctl := Throw (XUndefinedFun cx_g); kont := []; mem := cx_s0 |>
End

Definition cx_c_def:
 cx_c = <| ctl := Eval [] (ENum (NInt 1)); kont := []; mem := cx_s |>
End

val goals = [
("SRel_nt_table", “!sealed D k w s0 s.
    SRel sealed D k w s0 s <=> SRel_nt sealed D k w s0 s /\ s0.gfuns = s.gfuns”),
 ("call_rel_nt_of_table", “!sealed D j w g vs0 vs ks0 ks s0 s.
    fund_below sealed D (SUC j) ==> prim_compat_statement sealed D ==>
    buriJitKRef$KRel sealed D j w ks0 ks ==> AppAll sealed D j w ks0 ks ==>
    LIST_REL (VRel sealed D j w) vs0 vs ==> SRel_nt sealed D j w s0 s ==>
    s0.gfuns = s.gfuns ==>
    MoveRel sealed j w (call_named_r (jit_rules sealed) jit_profile g vs0 ks0 s0)
                       (call_named_r (jit_rules sealed) jit_profile g vs ks s)”),
 ("cx_src_move", “call_named_r (jit_rules []) jit_profile cx_g [] [] cx_s0 = MTau cx_c0”),
 ("cx_tgt_move", “call_named_r (jit_rules []) jit_profile cx_g [] [] cx_s = MTau cx_c”),
("cx_tables_differ", ``cx_s0.gfuns <> cx_s.gfuns``),
  ("call_rel_no_table_refuted", ``~(call_rel_nt_statement [] [])``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitKRefCallNoTableCex.JitKRefCallNoTableCex." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKRefCallNoTableCex.JitKRefCallNoTableCex." goals;
val _ = export_theory();
