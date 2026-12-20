open HolKernel Parse boolLib bossLib arithmeticTheory listTheory
     buriKLSyntaxTheory buriJitMachineTheory buriJitLowerRelTheory;
val _ = new_theory "buriJitEmitRuleStore";

(* rocq/JitEmitRuleStore.v has three constructor-free inductives.
   Expand its local sub and and notations pointwise below. *)
Type storeRelC = “:code -> num list list -> env -> num ->
  expr -> dest -> instr list -> instr list -> bool”
Type storeRelT = “:code -> num list list -> env -> num ->
  expr -> num -> instr list -> instr list -> bool”
Type storeRelO = “:code -> num list list -> env -> num ->
  expr -> operand -> num -> instr list -> instr list -> bool”
Type storeRelS = “:code -> num list list -> env -> num ->
  expr list -> operand list -> instr list -> instr list -> bool”
Type storeRelW = “:code -> num list list -> env -> num ->
  expr list -> instr list -> instr list -> bool”
Type storeRelA = “:code -> num list list -> env -> num ->
  num -> expr list -> (num # num) list -> instr list -> instr list -> bool”

Definition Rule_Store_def:
 Rule_Store (Cp:storeRelC) (Ct:storeRelT) (Co:storeRelO)
   (Cs:storeRelS) (Cw:storeRelW) (Ca:storeRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (d:dest)
   (r:instr list) (r':instr list) <=> F
End

Definition Rule_Store_All_def:
 Rule_Store_All PC QC PT QT PO QO PS QS PW QW PA QA =
   Rule_Store
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

Definition RuleT_Store_def:
 RuleT_Store (Cp:storeRelC) (Ct:storeRelT) (Co:storeRelO)
   (Cs:storeRelS) (Cw:storeRelW) (Ca:storeRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (l:num)
   (r:instr list) (r':instr list) <=> F
End

Definition RuleT_Store_All_def:
 RuleT_Store_All PC QC PT QT PO QO PS QS PW QW PA QA =
   RuleT_Store
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

Definition RuleO_Store_def:
 RuleO_Store (Cp:storeRelC) (Ct:storeRelT) (Co:storeRelO)
   (Cs:storeRelS) (Cw:storeRelW) (Ca:storeRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (opnd:operand) (top2:num)
   (r:instr list) (r':instr list) <=> F
End

Definition RuleO_Store_All_def:
 RuleO_Store_All PC QC PT QT PO QO PS QS PW QW PA QA =
   RuleO_Store
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

val goals = [
 ("Rule_Store_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e d r r'.
   Rule_Store PC PT PO PS PW PA c cv g top e d r r' ==>
   Rule_Store QC QT QO QS QW QA c cv g top e d r r'``),
 ("Rule_Store_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e d r r'.
   Rule_Store PC PT PO PS PW PA c cv g top e d r r' ==>
   Rule_Store_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e d r r'``),
 ("RuleT_Store_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e l r r'.
   RuleT_Store PC PT PO PS PW PA c cv g top e l r r' ==>
   RuleT_Store QC QT QO QS QW QA c cv g top e l r r'``),
 ("RuleT_Store_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e l r r'.
   RuleT_Store PC PT PO PS PW PA c cv g top e l r r' ==>
   RuleT_Store_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e l r r'``),
 ("RuleO_Store_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e opnd top2 r r'.
   RuleO_Store PC PT PO PS PW PA c cv g top e opnd top2 r r' ==>
   RuleO_Store QC QT QO QS QW QA c cv g top e opnd top2 r r'``),
 ("RuleO_Store_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e opnd top2 r r'.
   RuleO_Store PC PT PO PS PW PA c cv g top e opnd top2 r r' ==>
   RuleO_Store_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e opnd top2 r r'``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitEmitRuleStore.JitEmitRuleStore." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEmitRuleStore.JitEmitRuleStore." goals;
val _ = export_theory();
