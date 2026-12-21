open HolKernel Parse boolLib bossLib listTheory alistTheory integerTheory
     stringTheory ASCIInumbersTheory SpecializeTheory MachineTheory HeapTheory;
val _ = new_theory "Surface";

(* Canonical surface language of the heap replay examples. The sentinel #
   cannot occur in a valid identifier or a successful rendering. *)
Type names = “:(num # string) list”
Definition ident_def:
  ident s ⇔ s ≠ "" ∧ isLower (HD s) ∧
    EVERY (λc. isAlphaNum c ∨ c = #"." ∨ c = #"-") s ∧
    ¬MEM s ["true";"false";"if";"lambda";"defun";"do";"nova.invoke";
            "nova.perform";"cons";"hd";"tl";"call";"apply";"then";"q";"perform"]
End
Definition label_def:
  label (tab:names) i = case ALOOKUP tab i of NONE => "#" | SOME s => s
End
Definition decimal_def:
  decimal x = if fits x ∧ 0 ≤ x then num_to_dec_string (integer$Num x) else "#"
End
Definition token_def:
  (token kl HdK = "hd") ∧ (token kl TlK = "tl") ∧
  (token kl ConsK = "cons") ∧ (token kl PairK = "cons?") ∧
  (token kl NumK = "number?") ∧ (token kl AddK = "+") ∧
  (token kl SubK = "-") ∧ (token kl MulK = "*") ∧
  (token kl EqK = "=") ∧ (token kl LtK = "<") ∧
  (token kl PerformK = if kl then "nova.perform" else "perform") ∧
  (token kl opn = "#")
End
Definition joinK_def:
  (joinK [] = "") ∧
  (joinK (s::ss) = s ++ (if ss = [] then "" else " ") ++ joinK ss)
End
Definition arity_def:
  (arity (Lit Nil) = SOME (0:num)) ∧
  (arity (More x xs) = OPTION_MAP SUC (arity xs)) ∧
  (arity e = NONE)
End
Definition showK_def:
  (showK kl fnm v env tail (Lit Nil) = if tail then "" else if kl then "()" else "#") ∧
  (showK kl fnm v env tail (Lit (Num i)) = if kl ∧ ¬tail then decimal i else "#") ∧
  (showK kl fnm v env tail (Quoted Nil) = if kl ∨ tail then "#" else "(q ())") ∧
  (showK kl fnm v env tail (Quoted (Num i)) =
     if kl ∨ tail then "#" else "(q " ++ decimal i ++ ")") ∧
  (showK kl fnm v env tail (Var x) =
     if MEM x env ∧ ¬tail then label v x else "#") ∧
  (showK kl fnm v env tail (More x xs) =
     if tail then " " ++ showK kl fnm v env F x ++ showK kl fnm v env T xs else "#") ∧
  (showK kl fnm v env tail (Named f xs) =
     if tail then "#" else "(" ++ (if kl then "" else "call ") ++
       label fnm f ++ showK kl fnm v env T xs ++ ")") ∧
  (showK kl fnm v env tail (Prim opn xs) =
     if tail ∨ arity xs ≠ SOME (if MEM opn [HdK;TlK;PairK;NumK;PerformK] then 1 else 2)
     then "#" else "(" ++ token kl opn ++ showK kl fnm v env T xs ++ ")") ∧
  (showK kl fnm v env tail (Invoke f xs) =
     if tail ∨ arity xs ≠ SOME 1 then "#" else
       (if kl then "(nova.invoke " else "(apply ") ++ showK kl fnm v env F f ++
       showK kl fnm v env T xs ++ ")") ∧
  (showK kl fnm v env tail (Lam site (SOME x) b) =
     if tail then "#" else "(lambda " ++ label v x ++ " " ++
       showK kl fnm v (x::env) F b ++ ")") ∧
  (showK kl fnm v env tail (SeqK a b) =
     if tail then "#" else (if kl then "(do " else "(then ") ++
       showK kl fnm v env F a ++ " " ++ showK kl fnm v env F b ++ ")") ∧
  (showK kl fnm v env tail (IfK g a b) =
     if tail then "#" else "(if " ++ showK kl fnm v env F g ++ " " ++
       showK kl fnm v env F a ++ " " ++ showK kl fnm v env F b ++ ")") ∧
  (showK kl fnm v env tail e = "#")
End
Definition sites_def:
  (sites (Lam k a b) = k::sites b) ∧
  (sites (IfK g a b) = sites g ++ sites a ++ sites b) ∧
  (sites (SeqK a b) = sites a ++ sites b) ∧
  (sites (Named f a) = sites a) ∧ (sites (Prim opn a) = sites a) ∧
  (sites (Invoke a b) = sites a ++ sites b) ∧ (sites (More a b) = sites a ++ sites b) ∧
  (sites x = [])
End
Definition renderK_def:
  renderK kl fnm v (prog:functions) =
    let lines = MAP (λ(f,ps,b).
         (if kl then "(defun " else "(") ++ label fnm f ++ " (" ++
         joinK (MAP (label v) ps) ++ ") " ++ showK kl fnm v ps F b ++
         (if kl then ")\n" else ")")) prog
    in if kl then FLAT lines else "(" ++ joinK lines ++ ")\n"
End
Definition canonical_def:
  canonical kl fnm v prog entry name bytes ⇔
    MAP FST prog = GENLIST I (LENGTH prog) ∧
    MAP FST fnm = MAP FST prog ∧ label fnm entry = name ∧
    ALL_DISTINCT (MAP FST v) ∧ ALL_DISTINCT (MAP SND (fnm ++ v)) ∧
    EVERY ident (MAP SND (fnm ++ v)) ∧
    EVERY (λ(f,ps,b). ALL_DISTINCT ps) prog ∧
    (let ids = FLAT (MAP (λ(f,ps,b). sites b) prog) in ids = GENLIST I (LENGTH ids)) ∧
    ¬MEM #"#" bytes ∧ renderK kl fnm v prog = bytes
End
val _ = export_theory();
