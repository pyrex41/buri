open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     optionTheory stringTheory ASCIInumbersTheory buriWireTheory
     buriNativeValidationTheory buriEncoderTheory buriEncoderFrontendTheory;
val _ = new_theory "buriNative";

(* Fraction stores the predecessor of the positive denominator. *)
Datatype:
 value = Nil | Symbol string | Text string | Integer int | Fraction int num
       | Inexact int | Boolean bool | Pair value value | Character char | Handle num
End
Definition denominator_def:
 denominator d = (&(SUC d):int)
End
Definition same_def:
 (same Nil Nil = T) /\
 (same (Symbol s) (Symbol t) = (s = t)) /\
 (same (Text s) (Text t) = (s = t)) /\
 (same (Integer n) (Integer m) = (n = m)) /\
 (same (Inexact n) (Inexact m) = (n = m)) /\
 (same (Fraction n d) (Fraction m e) = (n * denominator e = m * denominator d)) /\
 (same (Boolean x) (Boolean y) = (x = y)) /\
 (same (Pair a b) (Pair c d) = (same a c /\ same b d)) /\
 (same (Character c) (Character d) = (c = d)) /\
 (same (Handle n) (Handle m) = (n = m)) /\
 (same _ _ = F)
End
Definition L_def:
 L xs = FOLDR Pair Nil xs
End
Definition elements_def:
 (elements Nil = SOME []) /\
 (elements (Pair h t) = OPTION_MAP (CONS h) (elements t)) /\
 (elements _ = NONE)
End
Definition names_def:
 (names [] = SOME []) /\
 (names (Symbol s::xs) = OPTION_MAP (CONS s) (names xs)) /\
 (names _ = NONE)
End
Definition spelling_def:
 spelling (z:int) = if z < 0 then #"-"::toString (Num (-z)) else toString (Num z)
End
Definition exact_def:
 exact v = case v of Integer _ => T | Fraction _ _ => T | _ => F
End
Definition numeric_def:
 numeric v = case v of Inexact _ => T | _ => exact v
End
Definition integral_def:
 integral v = case v of Fraction n d => (n % denominator d = 0) | _ => numeric v
End
(* Only exact division uses the quotient, so floor and truncation coincide. *)
Definition ratio_def:
 ratio (n:int) d = if d <= 0 then NONE else
   if n % d = 0 then SOME (Integer (n / d)) else SOME (Fraction n (Num d - 1))
End
Definition primitive_def:
 primitive (opr:string) args =
 if opr = "list" then SOME (L args)
 else case args of
   [x] =>
     if opr = "pair?" then SOME (Boolean (case x of Pair _ _ => T | _ => F))
     else if opr = "null?" then SOME (Boolean (x = Nil))
     else if opr = "number?" then SOME (Boolean (numeric x))
     else if opr = "integer?" then SOME (Boolean (integral x))
     else if opr = "exact?" then SOME (Boolean (exact x))
     else if opr = "boolean?" then SOME (Boolean (case x of Boolean _ => T | _ => F))
     else if opr = "string?" then SOME (Boolean (case x of Text _ => T | _ => F))
     else if opr = "symbol?" then SOME (Boolean (case x of Symbol _ => T | _ => F))
     else (case x of
        Pair a b => if opr = "car" then SOME a else if opr = "cdr" then SOME b else NONE
      | Symbol s => if opr = "symbol->string" then SOME (Text s) else NONE
      | Integer z => if opr = "floor" then SOME x else NONE
      | Fraction n d => if opr = "floor" then SOME (Integer (n / denominator d)) else NONE
      | Text s => if opr = "string-length" then SOME (Integer (&(LENGTH s))) else NONE
      | Character c => if opr = "string" then SOME (Text [c])
                       else if opr = "char->integer" then SOME (Integer (&(ORD c))) else NONE
      | _ => NONE)
 | [a;b] =>
     if opr = "cons" then SOME (Pair a b)
     else if opr = "equal?" then SOME (Boolean (same a b))
     else if opr = "eq?" then
       (case (a,b) of (Symbol s,Symbol t) => SOME (Boolean (s = t))
        | (Symbol _,_) => SOME (Boolean F) | (_,Symbol _) => SOME (Boolean F) | _ => NONE)
     else (case (a,b) of
       (Integer x,Integer y) =>
         if opr = "eqv?" then SOME (Boolean (x = y))
         else if opr = "number->string" /\ y = 10 then SOME (Text (spelling x))
         else if opr = "/" then ratio x y
         else if opr = "+" then SOME (Integer (x+y))
         else if opr = "-" then SOME (Integer (x-y))
         else if opr = "*" then SOME (Integer (x*y))
         else if opr = ">=" then SOME (Boolean (x >= y))
         else if opr = "<" then SOME (Boolean (x < y)) else NONE
     | (Text s,Text t) => if opr = "string-append" then SOME (Text (s ++ t)) else NONE
     | (Text s,Integer z) => if opr = "string-ref" /\ 0 <= z /\ Num z < LENGTH s
                             then SOME (Character (EL (Num z) s)) else NONE
     | _ => NONE)
 | [Text s;Integer a;Integer b] =>
     if opr = "substring" /\ 0 <= a /\ a <= b /\ b <= &(LENGTH s)
     then SOME (Text (TAKE (Num (b-a)) (DROP (Num a) s))) else NONE
 | _ => NONE
End
Datatype:
 expr = Lit value | Var string | If expr expr expr | Let string expr expr
      | And expr expr | Or expr expr | Call string (expr list)
End
Datatype:
 definition = Def (string list) expr
End
Definition params_def:
 params (Def ps e) = ps
End
Definition body_def:
 body (Def ps e) = e
End
val _ = type_abbrev ("program", ``:string -> definition option``);
val _ = type_abbrev ("env", ``:string -> value option``);
Definition bind_def:
 bind (rho:env) s v t = if t = s then SOME v else rho t
End
Definition arguments_def:
 (arguments (p::ps) (v::vs) = bind (arguments ps vs) p v) /\
 (arguments _ _ = (\t. NONE))
End

Definition decode_many_def:
 (decode_many f [] = SOME []) /\
 (decode_many f (x::xs) =
   case (f x,decode_many f xs) of (SOME e,SOME es) => SOME (e::es) | _ => NONE)
End
Definition decode_bindings_def:
 (decode_bindings f [] tail = tail) /\
 (decode_bindings f (x::xs) tail =
   case (elements x,decode_bindings f xs tail) of
     (SOME [Symbol s;a],SOME b) => OPTION_MAP (\e. Let s e b) (f a)
   | _ => NONE)
End
Definition decode_cases_def:
 (decode_cases f [] = NONE) /\
 (decode_cases f (x::xs) =
   case elements x of
     SOME [c;b] =>
       if c = Boolean T then (if xs = [] then f b else NONE)
       else (case (f c,f b,decode_cases f xs) of
          (SOME i,SOME j,SOME k) => SOME (If i j k) | _ => NONE)
   | _ => NONE)
End
Definition decode_form_def:
 decode_form f s xs =
   if s = "cond" then decode_cases f xs
   else if s = "and" then OPTION_MAP
     (\es. case FOLDR (\a tail. SOME (case tail of NONE => a | SOME b => And a b))
                  NONE es of SOME e => e | NONE => Lit (Boolean T)) (decode_many f xs)
   else if s = "or" then OPTION_MAP (FOLDR Or (Lit (Boolean F))) (decode_many f xs)
   else if s = "quote" /\ LENGTH xs = 1 then SOME (Lit (HD xs))
   else if s = "if" /\ LENGTH xs = 3 then
     (case decode_many f xs of SOME [c;a;b] => SOME (If c a b) | _ => NONE)
   else if (s = "let" \/ s = "let*") /\ LENGTH xs = 2 then
     (case elements (HD xs) of SOME bs =>
       if s = "let" /\ LENGTH bs <> 1 then NONE
       else decode_bindings f bs (f (EL 1 xs))
     | NONE => NONE)
   else OPTION_MAP (Call s) (decode_many f xs)
End
Definition decode_step_def:
 decode_step f v = case v of
   Text _ => SOME (Lit v) | Integer _ => SOME (Lit v) | Boolean _ => SOME (Lit v)
 | Symbol s => SOME (Var s)
 | _ => (case elements v of SOME (Symbol s::xs) => decode_form f s xs | _ => NONE)
End
Definition decode_def:
 (decode 0 = (\v. NONE)) /\ (decode (SUC n) = decode_step (decode n))
End

Datatype:
 result = Returned value | Raised value value | Exhausted | Unsupported
End
Definition external_def:
 external opr vs =
   if opr = "error" /\ LENGTH vs = 2 then Raised (HD vs) (EL 1 vs)
   else case primitive opr vs of SOME v => Returned v | NONE => Unsupported
End
Datatype:
 arguments_result = Values (value list) | ArgumentFailure result
End
Definition eval_many_def:
 (eval_many f [] = Values []) /\
 (eval_many f (e::es) =
   case f e of
     Returned v => (case eval_many f es of
       Values vs => Values (v::vs) | ArgumentFailure r => ArgumentFailure r)
   | r => ArgumentFailure r)
End
Definition eval_step_def:
 eval_step f (p:program) (rho:env) e =
   case e of
     Lit v => Returned v
   | Var s => (case rho s of SOME v => Returned v | NONE => Unsupported)
   | If c a b => (case f p rho c of
       Returned v => if v = Boolean F then f p rho b else f p rho a
     | other => other)
   | Let s a b => (case f p rho a of
       Returned v => f p (bind rho s v) b | other => other)
   | And a b => (case f p rho a of
       Returned v => if v = Boolean F then Returned v else f p rho b
     | other => other)
   | Or a b => (case f p rho a of
       Returned v => if v = Boolean F then f p rho b else Returned v
     | other => other)
   | Call s es => (case eval_many (f p rho) es of
       Values vs => (case p s of
         SOME d => if LENGTH (params d) = LENGTH vs
                   then f p (arguments (params d) vs) (body d) else Unsupported
       | NONE => external s vs)
     | ArgumentFailure r => r)
End
Definition eval_def:
 (eval 0 = (\p rho e. Exhausted)) /\ (eval (SUC n) = eval_step (eval n))
End

Definition native_string_def:
 (native_string WNil = "") /\
 (native_string (WCons c cs) = CHR (octet c)::native_string cs)
End
val _ = hide "untag";
Definition untag_def:
 (untag 0 d = NONE) /\
 (untag (SUC n) d =
   case d of Cons (Atom F k) args =>
     (case args of
       DNil => if k = buriEncoder$ws "nil" then SOME Nil else NONE
     | Cons a DNil =>
       if k = buriEncoder$ws "text" then OPTION_MAP (Text o native_string) (byte_string a)
       else (case a of
         Atom F s => if k = buriEncoder$ws "sym" then SOME (Symbol (native_string s)) else NONE
       | Atom T s => if k = buriEncoder$ws "num" then OPTION_MAP Integer (parse_integer s)
                     else if k = buriEncoder$ws "bool" /\ s = buriEncoder$ws "0" then SOME (Boolean F)
                     else if k = buriEncoder$ws "bool" /\ s = buriEncoder$ws "1" then SOME (Boolean T)
                     else NONE
       | _ => NONE)
     | Cons a (Cons b DNil) =>
       if k = buriEncoder$ws "pair" then
         (case (untag n a,untag n b) of (SOME x,SOME y) => SOME (Pair x y) | _ => NONE)
       else NONE
     | _ => NONE)
   | _ => NONE)
End
Definition decode_definition_def:
 decode_definition fuel d = case elements d of
   SOME [Symbol s;Pair (Symbol name) args;b] =>
     if s = "define" then
       (case (elements args,decode fuel b) of
          (SOME ps,SOME e) => OPTION_MAP (\ns. (name,Def ns e)) (names ps)
        | _ => NONE)
     else NONE
 | _ => NONE
End
Definition definitions_def:
 (definitions fuel [] = SOME []) /\
 (definitions fuel (x::xs) =
   case (decode_definition fuel x,definitions fuel xs) of
     (SOME d,SOME ds) => SOME (d::ds) | _ => NONE)
End
Definition lookup_def:
 (lookup [] (name:string) = (NONE:definition option)) /\
 (lookup ((s,d)::ds) name = if name = s then SOME d else lookup ds name)
End
Definition run_def:
 run fuel ds name args = case lookup ds name of
   SOME d => if LENGTH (params d) = LENGTH args
             then eval fuel (lookup ds) (arguments (params d) args) (body d)
             else Unsupported
 | NONE => Unsupported
End
val _ = export_theory();
