open HolKernel Parse boolLib bossLib arithmeticTheory listTheory
     buriKLSyntaxTheory buriJitMachineTheory buriJitLowerRelTheory;
val _ = new_theory "buriJitEmitRuleEq";

(* rocq/JitEmitRuleEq.v has three constructor-free inductives.
   Expand its local sub and and notations pointwise below. *)
Type eqRelC = “:code -> num list list -> env -> num ->
  expr -> dest -> instr list -> instr list -> bool”
Type eqRelT = “:code -> num list list -> env -> num ->
  expr -> num -> instr list -> instr list -> bool”
Type eqRelO = “:code -> num list list -> env -> num ->
  expr -> operand -> num -> instr list -> instr list -> bool”
Type eqRelS = “:code -> num list list -> env -> num ->
  expr list -> operand list -> instr list -> instr list -> bool”
Type eqRelW = “:code -> num list list -> env -> num ->
  expr list -> instr list -> instr list -> bool”
Type eqRelA = “:code -> num list list -> env -> num ->
  num -> expr list -> (num # num) list -> instr list -> instr list -> bool”

Definition Rule_Eq_def:
 Rule_Eq (Cp:eqRelC) (Ct:eqRelT) (Co:eqRelO)
   (Cs:eqRelS) (Cw:eqRelW) (Ca:eqRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (d:dest)
   (r:instr list) (r':instr list) <=> F
End

Definition Rule_Eq_All_def:
 Rule_Eq_All PC QC PT QT PO QO PS QS PW QW PA QA =
   Rule_Eq
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

Definition RuleT_Eq_def:
 RuleT_Eq (Cp:eqRelC) (Ct:eqRelT) (Co:eqRelO)
   (Cs:eqRelS) (Cw:eqRelW) (Ca:eqRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (l:num)
   (r:instr list) (r':instr list) <=> F
End

Definition RuleT_Eq_All_def:
 RuleT_Eq_All PC QC PT QT PO QO PS QS PW QW PA QA =
   RuleT_Eq
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

Definition RuleO_Eq_def:
 RuleO_Eq (Cp:eqRelC) (Ct:eqRelT) (Co:eqRelO)
   (Cs:eqRelS) (Cw:eqRelW) (Ca:eqRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (opnd:operand) (top2:num)
   (r:instr list) (r':instr list) <=> F
End

Definition RuleO_Eq_All_def:
 RuleO_Eq_All PC QC PT QT PO QO PS QS PW QW PA QA =
   RuleO_Eq
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

val goals = [
 ("Rule_Eq_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e d r r'.
   Rule_Eq PC PT PO PS PW PA c cv g top e d r r' ==>
   Rule_Eq QC QT QO QS QW QA c cv g top e d r r'``),
 ("Rule_Eq_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e d r r'.
   Rule_Eq PC PT PO PS PW PA c cv g top e d r r' ==>
   Rule_Eq_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e d r r'``),
 ("RuleT_Eq_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e l r r'.
   RuleT_Eq PC PT PO PS PW PA c cv g top e l r r' ==>
   RuleT_Eq QC QT QO QS QW QA c cv g top e l r r'``),
 ("RuleT_Eq_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e l r r'.
   RuleT_Eq PC PT PO PS PW PA c cv g top e l r r' ==>
   RuleT_Eq_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e l r r'``),
 ("RuleO_Eq_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e opnd top2 r r'.
   RuleO_Eq PC PT PO PS PW PA c cv g top e opnd top2 r r' ==>
   RuleO_Eq QC QT QO QS QW QA c cv g top e opnd top2 r r'``),
 ("RuleO_Eq_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e opnd top2 r r'.
   RuleO_Eq PC PT PO PS PW PA c cv g top e opnd top2 r r' ==>
   RuleO_Eq_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e opnd top2 r r'``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitEmitRuleEq.JitEmitRuleEq." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEmitRuleEq.JitEmitRuleEq." goals;
val _ = export_theory();
