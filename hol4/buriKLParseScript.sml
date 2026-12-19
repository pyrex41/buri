open HolKernel Parse boolLib bossLib arithmeticTheory listTheory stringTheory
     optionTheory buriKLSyntaxTheory buriKLValueTheory;
val _ = new_theory "buriKLParse";

Definition kw_def:
 kw s = of_string s
End
Definition keyword_def:
 keyword s = EXISTS (text_eqb s)
   (MAP kw ["lambda";"let";"if";"and";"or";"cond";"trap-error";"defun";"freeze";"type"])
End
Definition bound_def:
 bound scope s = EXISTS (text_eqb s) scope
End
Definition symbols_def:
 (symbols VNil = SOME []) /\
 (symbols (VCons (VSym x) d) = OPTION_MAP (CONS x) (symbols d)) /\
 (symbols _ = NONE)
End
Definition parse_args_def:
 (parse_args read VNil = SOME []) /\
 (parse_args read (VCons a d) =
   case (read a,parse_args read d) of
     (SOME e,SOME es) => SOME (e::es) | _ => NONE) /\
 (parse_args read _ = NONE)
End
Definition parse_clauses_def:
 (parse_clauses read VNil = SOME []) /\
 (parse_clauses read (VCons (VCons c (VCons b VNil)) more) =
   case (read c,read b,parse_clauses read more) of
     (SOME ec,SOME eb,SOME cs) => SOME ((ec,eb)::cs) | _ => NONE) /\
 (parse_clauses read _ = NONE)
End
Definition parse_two_def:
 (parse_two read f (VCons a (VCons b VNil)) =
   case (read a,read b) of (SOME x,SOME y) => SOME (f x y) | _ => NONE) /\
 (parse_two read f _ = NONE)
End
Definition parse_symbol_def:
 parse_symbol read scope s t =
    if text_eqb s (kw "lambda") then
      (case t of VCons (VSym x) (VCons b VNil) =>
         OPTION_MAP (ELam x) (read (x::scope) b) | _ => NONE)
    else if text_eqb s (kw "let") then
      (case t of VCons (VSym x) (VCons a (VCons b VNil)) =>
         (case (read scope a,read (x::scope) b) of
            (SOME ea,SOME eb) => SOME (ELet x ea eb) | _ => NONE)
       | _ => NONE)
    else if text_eqb s (kw "if") then
      (case t of VCons c (VCons a (VCons b VNil)) =>
         (case (read scope c,read scope a,read scope b) of
            (SOME ec,SOME ea,SOME eb) => SOME (EIf ec ea eb) | _ => NONE)
       | _ => NONE)
    else if text_eqb s (kw "and") then parse_two (read scope) EAnd t
    else if text_eqb s (kw "or") then parse_two (read scope) EOr t
    else if text_eqb s (kw "cond") then OPTION_MAP ECond (parse_clauses (read scope) t)
    else if text_eqb s (kw "trap-error") then parse_two (read scope) ETrap t
    else if text_eqb s (kw "defun") then
      (case t of VCons (VSym f) (VCons ps (VCons b VNil)) =>
         (case symbols ps of SOME xs => OPTION_MAP (EDefun f xs) (read xs b)
          | NONE => NONE)
       | _ => NONE)
    else if text_eqb s (kw "freeze") then
      (case t of VCons a VNil => OPTION_MAP EFreeze (read scope a) | _ => NONE)
    else if text_eqb s (kw "type") then
      (case t of VCons a (VCons _ VNil) => OPTION_MAP EType (read scope a) | _ => NONE)
    else if bound scope s then OPTION_MAP (EApp (EVar s)) (parse_args (read scope) t)
    else OPTION_MAP (ECall s) (parse_args (read scope) t)
End

(* Each recursive expression is a strict subtree. Compute the bound from
   the input. Its sufficiency is a separate correspondence obligation. *)
Definition parse_depth_def:
 (parse_depth (VCons h t) = SUC (MAX (parse_depth h) (parse_depth t))) /\
 (parse_depth _ = 1)
End
Definition parse_at_def:
 (parse_at 0 scope v = NONE) /\
 (parse_at (SUC n) scope v =
    case v of VNum x => SOME (ENum x) | VStr t => SOME (EStr t)
    | VBool b => SOME (EBool b) | VNil => SOME ENil
    | VSym s => SOME (if bound scope s then EVar s else ESym s)
    | VCons h t =>
       (case h of VSym s => parse_symbol (parse_at n) scope s t
        | _ => (case (parse_at n scope h,parse_args (parse_at n scope) t) of
                   (SOME eh,SOME es) => SOME (EApp eh es) | _ => NONE))
    | _ => NONE)
End
Definition parse_def:
 parse scope v = parse_at (parse_depth v) scope v
End
val _ = export_theory();
