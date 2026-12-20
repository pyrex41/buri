open HolKernel Parse boolLib bossLib arithmeticTheory listTheory
     buriKLSyntaxTheory buriJitMachineTheory buriJitLowerRelTheory;
val _ = new_theory "buriJitEmitRuleDoFold";

(* rocq/JitEmitRuleDoFold.v has three constructor-free inductives.
   Expand its local sub and and notations pointwise below. *)
Type doFoldRelC = “:code -> num list list -> env -> num ->
  expr -> dest -> instr list -> instr list -> bool”
Type doFoldRelT = “:code -> num list list -> env -> num ->
  expr -> num -> instr list -> instr list -> bool”
Type doFoldRelO = “:code -> num list list -> env -> num ->
  expr -> operand -> num -> instr list -> instr list -> bool”
Type doFoldRelS = “:code -> num list list -> env -> num ->
  expr list -> operand list -> instr list -> instr list -> bool”
Type doFoldRelW = “:code -> num list list -> env -> num ->
  expr list -> instr list -> instr list -> bool”
Type doFoldRelA = “:code -> num list list -> env -> num ->
  num -> expr list -> (num # num) list -> instr list -> instr list -> bool”

Definition Rule_DoFold_def:
 Rule_DoFold (Cp:doFoldRelC) (Ct:doFoldRelT) (Co:doFoldRelO)
   (Cs:doFoldRelS) (Cw:doFoldRelW) (Ca:doFoldRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (d:dest)
   (r:instr list) (r':instr list) <=> F
End

Definition Rule_DoFold_All_def:
 Rule_DoFold_All PC QC PT QT PO QO PS QS PW QW PA QA =
   Rule_DoFold
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

Definition RuleT_DoFold_def:
 RuleT_DoFold (Cp:doFoldRelC) (Ct:doFoldRelT) (Co:doFoldRelO)
   (Cs:doFoldRelS) (Cw:doFoldRelW) (Ca:doFoldRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (l:num)
   (r:instr list) (r':instr list) <=> F
End

Definition RuleT_DoFold_All_def:
 RuleT_DoFold_All PC QC PT QT PO QO PS QS PW QW PA QA =
   RuleT_DoFold
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

Definition RuleO_DoFold_def:
 RuleO_DoFold (Cp:doFoldRelC) (Ct:doFoldRelT) (Co:doFoldRelO)
   (Cs:doFoldRelS) (Cw:doFoldRelW) (Ca:doFoldRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (opnd:operand) (top2:num)
   (r:instr list) (r':instr list) <=> F
End

Definition RuleO_DoFold_All_def:
 RuleO_DoFold_All PC QC PT QT PO QO PS QS PW QW PA QA =
   RuleO_DoFold
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

val goals = [
 ("Rule_DoFold_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e d r r'.
   Rule_DoFold PC PT PO PS PW PA c cv g top e d r r' ==>
   Rule_DoFold QC QT QO QS QW QA c cv g top e d r r'``),
 ("Rule_DoFold_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e d r r'.
   Rule_DoFold PC PT PO PS PW PA c cv g top e d r r' ==>
   Rule_DoFold_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e d r r'``),
 ("RuleT_DoFold_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e l r r'.
   RuleT_DoFold PC PT PO PS PW PA c cv g top e l r r' ==>
   RuleT_DoFold QC QT QO QS QW QA c cv g top e l r r'``),
 ("RuleT_DoFold_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e l r r'.
   RuleT_DoFold PC PT PO PS PW PA c cv g top e l r r' ==>
   RuleT_DoFold_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e l r r'``),
 ("RuleO_DoFold_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e opnd top2 r r'.
   RuleO_DoFold PC PT PO PS PW PA c cv g top e opnd top2 r r' ==>
   RuleO_DoFold QC QT QO QS QW QA c cv g top e opnd top2 r r'``),
 ("RuleO_DoFold_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e opnd top2 r r'.
   RuleO_DoFold PC PT PO PS PW PA c cv g top e opnd top2 r r' ==>
   RuleO_DoFold_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e opnd top2 r r'``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitEmitRuleDoFold.JitEmitRuleDoFold." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEmitRuleDoFold.JitEmitRuleDoFold." goals;
val _ = export_theory();
