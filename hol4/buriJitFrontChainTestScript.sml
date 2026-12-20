open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKRefTheory buriJitKRefBaseTheory buriJitFrontCheckTheory;
val _ = new_theory "buriJitFrontChainTest";
val _ = numLib.prefer_num();

Definition is_lit_def:
 is_lit e = IS_SOME (buriJitLowerRel$lit_val e)
End

Definition rule_if_true_def:
 (rule_if_true : rule) = (\check g e0 e.
   case e0 of
     EIf (EBool T) a _ => check g a e
   | _ => F)
End

Definition rule_let_lit_def:
 (rule_let_lit : rule) = (\check g e0 e.
   case e0 of
     ELet x a (EVar y) => buriKLSyntax$text_eqb x y /\ is_lit a /\ check g a e
   | _ => F)
End

Definition x_name_def:
 x_name = buriKLSyntax$of_string "x"
End

Definition chain_src_def:
 chain_src = EIf (EBool T) (ELet x_name (ENum (NInt 5)) (EVar x_name)) (ENum (NInt 0))
End

Definition chain_tgt_def:
 chain_tgt = ENum (NInt 5)
End

val goals = [
("sval_lit", “!rho a v. lit_val a = SOME v ==> sval rho a = SOME v”),
 ("rule_if_true_sound", “!sealed D. rule_sound sealed D rule_if_true”),
 ("srun_same_next", “!sealed c0 c0'.
   next_r (jit_rules sealed) jit_profile c0 = next_r (jit_rules sealed) jit_profile c0' ==>
   running_state c0 = T ==> running_state c0' = T ==>
   c0.kont = c0'.kont ==> c0.mem = c0'.mem ==>
   !t cf. srun sealed c0' t cf ==> (cf = c0' /\ t = []) \/ srun sealed c0 t cf”),
 ("obs_same_next", “!sealed k w c0 c0' c.
   next_r (jit_rules sealed) jit_profile c0 = next_r (jit_rules sealed) jit_profile c0' ==>
   running_state c0 = T ==> running_state c0' = T ==>
   c0.kont = c0'.kont ==> c0.mem = c0'.mem ==>
   (!v s. c0' <> <|ctl := Ret v; kont := []; mem := s|>) ==>
   ObsT sealed k w c0' c ==> ObsT sealed k w c0 c”),
 ("rule_let_lit_sound", “!sealed D. rule_sound sealed D rule_let_lit”),
 ("toy_rules_sound", “!sealed D. EVERY (rule_sound sealed D) [rule_if_true; rule_let_lit]”),
 ("chain_accepted", “fchk [rule_if_true; rule_let_lit] 4 [] chain_src chain_tgt = T”),
 ("chain_rejected_without_if", “fchk [rule_let_lit] 4 [] chain_src chain_tgt = F”),
("chain_rejected_without_let", “fchk [rule_if_true] 4 [] chain_src chain_tgt = F”),
 ("chain_rejected_without_if_any_fuel", “!n. fchk [rule_let_lit] n [] chain_src chain_tgt = F”),
 ("chain_rejected_without_let_any_fuel", “!n. fchk [rule_if_true] n [] chain_src chain_tgt = F”),
 ("chain_kref", “!sealed D. FrontHyps sealed D ==> KRef sealed D [] chain_src chain_tgt”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitFrontChainTest.JitFrontChainTest." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitFrontChainTest.JitFrontChainTest." goals;
val _ = export_theory();
