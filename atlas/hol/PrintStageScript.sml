open HolKernel Parse boolLib bossLib listTheory integerTheory stringTheory ASCIInumbersTheory
     SpecializeTheory MachineTheory;
val _=new_theory "PrintStage";
Definition spell_def:
 spell (words:string list) i = EL i words
End
Definition namedK_def:
 namedK (pref:string) off root i =
   if i = root then pref else pref ++ num_to_dec_string (off+i)
End
Definition printOp_def:
 (printOp HdK = "hd") ∧ (printOp TlK = "tl") ∧ (printOp EqK = "=") ∧
 (printOp PairK = "cons?") ∧ (printOp NumK = "number?") ∧
 (printOp ConsK = "cons") ∧ (printOp AddK = "+") ∧ (printOp SubK = "-") ∧
 (printOp MulK = "*") ∧ (printOp LtK = "<") ∧
 (printOp PerformK = "nova.perform") ∧ (printOp RaiseK = "simple-error") ∧
 (printOp _ = "#")
End
Definition printAtom_def:
 (printAtom words env Nil = "()") ∧
 (printAtom words env (Num i) =
  if i < 0 then "-" ++ num_to_dec_string (integer$Num (-i)) else num_to_dec_string (integer$Num i)) ∧
 (printAtom words env (Sym x) =
   if MEM x env then "(intern \"" ++ spell words x ++ "\")" else spell words x) ∧
 (printAtom words env _ = "#")
End
Definition showExpr_def:
 (showExpr w f env tail (Var x) = spell w x) ∧
 (showExpr w f env tail (Lit d) = if tail then "" else printAtom w env d) ∧
 (showExpr w f env tail (More x xs) =
   " " ++ showExpr w f env F x ++ showExpr w f env T xs) ∧
 (showExpr w f env tail (Named i a) =
   "(" ++ f i ++ showExpr w f env T a ++ ")") ∧
 (showExpr w f env tail (Prim op a) =
   "(" ++ printOp op ++ showExpr w f env T a ++ ")") ∧
 (showExpr w f env tail (Invoke x a) =
   "(nova.invoke " ++ showExpr w f env F x ++ showExpr w f env T a ++ ")") ∧
 (showExpr w f env tail (Lam site (SOME x) b) =
   "(lambda " ++ spell w x ++ " " ++ showExpr w f (x::env) F b ++ ")") ∧
 (showExpr w f env tail (SeqK x y) =
   "(do " ++ showExpr w f env F x ++ " " ++ showExpr w f env F y ++ ")") ∧
 (showExpr w f env tail (IfK x y z) =
   "(if " ++ showExpr w f env F x ++ " " ++ showExpr w f env F y ++
   " " ++ showExpr w f env F z ++ ")") ∧
 (showExpr w f env tail _ = "#")
End
Definition formals_def:
 (formals w [] = "") ∧
 (formals w (x::xs) = spell w x ++ (if xs=[] then "" else " " ++ formals w xs))
End
Definition sourceLine_def:
 sourceLine w f (i,ps,b) = "(defun " ++ f i ++ " (" ++ formals w ps ++ ") " ++
   showExpr w f ps F b ++ ")"
End
Definition bracket_def:
 bracket c = if c = #"(" then #"[" else if c = #")" then #"]" else c
End
Definition texts_def:
 texts w f p =
   let lines = MAP (sourceLine w f) p in
   (MAP (λs. s ++ "\n") lines, MAP (λs. "(eval-kl " ++ MAP bracket s ++ ")\n") lines)
End
val _=export_theory();
