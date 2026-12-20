open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory sumTheory buriCLLoweringTheory;
val _ = new_theory "buriPortReader";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["nl","dq","bs","is_space","is_delim","skip_line","word","str_lit","bar","lex","digit","all_digits","numeric","decimal_chars","has_digit","decimal","up","upcase","atom","one","seq","forms","read","to_list"];

Datatype:
 tok = TOpen | TClose | TQuote | TStr string | TAtom string | TBar string
End
Definition nl_def:
 nl = CHR 10
End
Definition dq_def:
 dq = CHR 34
End
Definition bs_def:
 bs = CHR 92
End
Definition is_space_def:
 is_space c = (c = #" " \/ c = nl \/ c = CHR 13 \/ c = CHR 9)
End
Definition is_delim_def:
 is_delim cl c = (is_space c \/ c = #"(" \/ c = #")" \/ c = #"[" \/ c = #"]" \/
    c = dq \/ c = #";" \/ c = #"'" \/ (cl /\ c = #"|"))
End
Definition skip_line_def:
 (skip_line [] = []) /\
 (skip_line (c::r) = if c = nl then r else skip_line r)
End
Definition word_def:
 (word cl [] = ("","")) /\
 (word cl (c::r) = if is_delim cl c then ("",c::r)
                   else let (a,b) = word cl r in (c::a,b))
End
Definition str_lit_def:
 (str_lit [] = NONE) /\
 (str_lit (c::r) =
    if c = dq then SOME ("",r)
    else if c = bs then
      (case r of [] => NONE | d::rest => OPTION_MAP (λ(a,b). (d::a,b)) (str_lit rest))
    else OPTION_MAP (λ(a,b). (c::a,b)) (str_lit r))
Termination
 WF_REL_TAC `measure LENGTH` >> simp []
End
Definition bar_def:
 (bar [] = NONE) /\
 (bar (c::r) = if c = #"|" then SOME ("",r)
               else OPTION_MAP (λ(a,b). (c::a,b)) (bar r))
End
Definition lex_def:
 (lex 0 cl s = NONE) /\
 (lex (SUC n) cl s =
   case s of [] => SOME []
   | c::r =>
     if is_space c then lex n cl r
     else if c = #";" then lex n cl (skip_line r)
     else if c = #"(" \/ c = #"[" then OPTION_MAP (CONS TOpen) (lex n cl r)
     else if c = #")" \/ c = #"]" then OPTION_MAP (CONS TClose) (lex n cl r)
     else if c = #"'" then OPTION_MAP (CONS TQuote) (lex n cl r)
     else if c = dq then (case str_lit r of
       SOME (a,b) => OPTION_MAP (CONS (TStr a)) (lex n cl b) | NONE => NONE)
     else if cl /\ c = #"|" then (case bar r of
       SOME (a,b) => OPTION_MAP (CONS (TBar a)) (lex n cl b) | NONE => NONE)
     else let (a,b) = word cl s in
          if a = "" then NONE else OPTION_MAP (CONS (TAtom a)) (lex n cl b))
End
Definition digit_def:
 digit c = (48 <= ORD c /\ ORD c <= 57)
End
Definition all_digits_def:
 (all_digits [] = F) /\
 (all_digits (c::r) = if r = [] then digit c else digit c /\ all_digits r)
End
Definition numeric_def:
 numeric s = (case s of [] => F | c::r => if c = #"-" then all_digits r else all_digits s)
End
Definition decimal_chars_def:
 (decimal_chars [] = T) /\
 (decimal_chars (c::r) = ((digit c \/ c = #".") /\ decimal_chars r))
End
Definition has_digit_def:
 (has_digit [] = F) /\
 (has_digit (c::r) = (digit c \/ has_digit r))
End
Definition decimal_def:
 decimal s = (case s of [] => F | c::r =>
   if c = #"-" then decimal_chars r /\ has_digit r else decimal_chars s /\ has_digit s)
End
Definition up_def:
 up c = if 97 <= ORD c /\ ORD c <= 122 then CHR (ORD c - 32) else c
End
Definition upcase_def:
 (upcase [] = []) /\ (upcase (c::r) = up c :: upcase r)
End
Definition atom_def:
 atom cl a = if decimal a then buriCLLowering$VNum a
   else if cl then (if upcase a = "NIL" then buriCLLowering$VNil else buriCLLowering$VSym (upcase a))
   else buriCLLowering$VSym a
End
Definition one_def:
 (one 0 cl ts = NONE) /\
 (one (SUC n) cl ts = case ts of
    TAtom a::r => SOME (atom cl a,r)
  | TBar s::r => SOME (buriCLLowering$VSym s,r)
  | TStr s::r => SOME (buriCLLowering$VStr s,r)
  | TQuote::r => (case one n cl r of
      SOME (d,r') => SOME (buriCLLowering$VCons (buriCLLowering$VSym (if cl then "QUOTE" else "quote"))
                            (buriCLLowering$VCons d buriCLLowering$VNil),r')
    | NONE => NONE)
  | TOpen::r => seq n cl r
  | _ => NONE) /\
 (seq 0 cl ts = NONE) /\
 (seq (SUC n) cl ts = case ts of
    TClose::r => SOME (buriCLLowering$VNil,r)
  | _ => (case one n cl ts of
      SOME (a,r) => OPTION_MAP (λ(b,r'). (buriCLLowering$VCons a b,r')) (seq n cl r)
    | NONE => NONE))
Termination
 WF_REL_TAC `measure (λz. case z of INL a => FST a | INR b => FST b)` >> simp []
End
Definition forms_def:
 (forms 0 cl ts = if ts = [] then SOME [] else NONE) /\
 (forms (SUC n) cl ts = if ts = [] then SOME [] else
   case one n cl ts of SOME (a,r) => OPTION_MAP (CONS a) (forms n cl r) | NONE => NONE)
End
Definition read_def:
 read cl s = case lex (SUC (LENGTH s)) cl s of
   SOME ts => forms (SUC (LENGTH ts)) cl ts | NONE => NONE
End
Definition to_list_def:
 (to_list buriCLLowering$VNil = SOME []) /\
 (to_list (buriCLLowering$VCons a b) = OPTION_MAP (CONS a) (to_list b)) /\
 (to_list _ = NONE)
End

val _ = export_theory();
