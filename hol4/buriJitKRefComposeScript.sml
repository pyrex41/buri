open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitLowerRelTheory buriJitLowerKontTheory buriJitKRefTheory;
val _ = new_theory "buriJitKRefCompose";
val _ = numLib.prefer_num();


val goals = [
("VR_fo", “!v v'. buriJitLowerRel$VR v v' ==> buriJitKRef$fo v”),
 ("ArgsAt_fo", “!st a args. buriJitLowerKont$ArgsAt st a args ==>
    EVERY buriJitKRef$fo args”),
 (* Rocq combine truncates even when the input lengths differ. *)
 ("combine_fo", “!(ps:num list list) args. EVERY buriJitKRef$fo args ==>
    EVERY (\p. buriJitKRef$fo (SND p))
      (ZIP (TAKE (MIN (LENGTH ps) (LENGTH args)) ps,
            TAKE (MIN (LENGTH ps) (LENGTH args)) args))”),
 ("lookup_combine", “!(ps:num list list) (args:buriKLValue$value list) x.
    LENGTH ps = LENGTH args ==> MEM x ps ==>
    ?v. buriKLValue$lookup x (ZIP (ps,args)) = SOME v”),
("call_preservation_src_of_fundamental", ``!sealed D E pt.
   buriJitKRef$fundamental_statement sealed D ==>
   buriJitKRef$call_preservation_src_statement sealed D E pt``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitKRefCompose.JitKRefCompose." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKRefCompose.JitKRefCompose." goals;
val _ = export_theory();
