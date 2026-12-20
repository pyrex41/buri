open HolKernel Parse boolLib bossLib arithmeticTheory listTheory stringTheory optionTheory;
local open buriCLPortGuardTheory buriCLPortCaptureTheory in end;
val _ = new_theory "buriCLLowering";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["P","B","A","OPT","SEQ","binding","lookup","res","neg","run","guard","source","other","prim","call","St","K","I","o"];
Datatype:
 src = SSym string | SStr string | SNum string | SBar | SParen srcs | SBrack srcs ;
 srcs = SNil | SCons src srcs
End

Definition src_eqb_def:
 (src_eqb (SSym x) (SSym y) = (x = y)) /\
 (src_eqb (SStr x) (SStr y) = (x = y)) /\
 (src_eqb (SNum x) (SNum y) = (x = y)) /\
 (src_eqb SBar SBar = T) /\
 (src_eqb (SParen x) (SParen y) = srcs_eqb x y) /\
 (src_eqb (SBrack x) (SBrack y) = srcs_eqb x y) /\
 (src_eqb _ _ = F) /\
 (srcs_eqb SNil SNil = T) /\
 (srcs_eqb (SCons x xs) (SCons y ys) = (src_eqb x y /\ srcs_eqb xs ys)) /\
 (srcs_eqb _ _ = F)
Termination
 WF_REL_TAC `measure (λz. case z of INL (x,y) => src_size x | INR (xs,ys) => srcs_size xs)` >>
 simp [DB.fetch "buriCLLowering" "src_size_def"]
End

Definition mk_def:
 (mk [] = SNil) /\ (mk (x::r) = SCons x (mk r))
End

Definition P_def:
 P l = SParen (mk l)
End

Definition B_def:
 B l = SBrack (mk l)
End

Definition A_def:
 A = SSym
End

Definition cl__def:
 cl_ x = P [A "cl"; A x]
End

Definition kl__def:
 kl_ x = P [A "kl"; A x]
End

Definition opt__def:
 opt_ x = P [A "optimise-boolean-check"; A x]
End

Definition ce__def:
 ce_ x = P [A "compile-expression"; A x; A "Scope"]
End

Definition is__def:
 is_ x y = P [A "="; A x; cl_ y]
End

Definition expected_package_def:
 expected_package = P [A "package"; A "shen-cl"; B (MAP A
 ["progn"; "quote"; "null"; "car"; "cdr"; "list-length"; "t"; "nil";
  "numberp"; "stringp"; "consp"; "funcall";
  "list"; "eq"; "eql"; "equal"; "equalp"; "let*";
  "setq";
  "shen.pvar?"; "shen-cl.absvector-p"; "shen-cl.integral-p";
  "shen-cl.boolean-p"; "shen-cl.pvar-p";
  "lisp.defun"; "lisp.lambda"; "lisp.block"; "lisp.";
  "%%return"; "return"; "%%goto-label"; "go";
  "%%let-label"; "block"; "tagbody"])]
End

Definition expected_emit_boolean_def:
 expected_emit_boolean = P [A "define"; A "emit-boolean";
 A "Predicate"; A "->"; B [cl_ "if"; A "Predicate"; B [cl_ "quote"; A "true"]; B [cl_ "quote"; A "false"]]]
End

Definition equal2_def:
 equal2 x y = B [A "equal?"; x; y]
End

Definition expected_optimise_def:
 expected_optimise = P ([A "define"; A "optimise-boolean-check";
 B [A "If"; A "Test"; B [A "Quote"; A "true"]; B [A "Quote"; A "false"]]; A "->"; A "Test";
   A "where"; P [A "and"; is_ "If" "if"; is_ "Quote" "quote"];
 B [A "Let"; A "Bindings"; A "Body"]; A "->"; B [A "Let"; A "Bindings"; opt_ "Body"];
   A "where"; P [A "or"; is_ "Let" "let"; is_ "Let" "let*"];
 B [A "Progn"; SBar; A "Forms"]; A "->"; B [A "Progn"; SBar; P [A "optimise-boolean-sequence"; A "Forms"]];
   A "where"; is_ "Progn" "progn";
 B [A "If"; A "Test"; A "Then"; A "Else"]; A "->"; B [A "If"; A "Test"; opt_ "Then"; opt_ "Else"];
   A "where"; is_ "If" "if";
 B [A "cons?"; A "X"]; A "->"; B [cl_ "consp"; A "X"];
 B [A "string?"; A "X"]; A "->"; B [cl_ "stringp"; A "X"];
 B [A "number?"; A "X"]; A "->"; B [cl_ "numberp"; A "X"];
 B [A "empty?"; A "X"]; A "->"; B [cl_ "null"; A "X"];
 B [A "and"; A "P"; A "Q"]; A "->"; B [cl_ "and"; opt_ "P"; opt_ "Q"];
 B [A "or"; A "P"; A "Q"]; A "->"; B [cl_ "or"; opt_ "P"; opt_ "Q"];
 B [A "not"; A "P"]; A "->"; B [cl_ "not"; opt_ "P"];
 equal2 (A "X") (B [A "Quote"; B []]); A "->"; B [cl_ "null"; A "X"]; A "where"; is_ "Quote" "quote";
 equal2 (B [A "Quote"; B []]) (A "X"); A "->"; B [cl_ "null"; A "X"]; A "where"; is_ "Quote" "quote";
 equal2 (B [A "fail"]) (A "X"); A "->"; B [cl_ "eq"; B [A "fail"]; A "X"];
 equal2 (A "X") (B [A "fail"]); A "->"; B [cl_ "eq"; A "X"; B [A "fail"]];
 equal2 (A "S") (A "X"); A "->"; B [cl_ "equal"; A "S"; A "X"]; A "where"; P [A "string?"; A "S"];
 equal2 (A "X") (A "S"); A "->"; B [cl_ "equal"; A "X"; A "S"]; A "where"; P [A "string?"; A "S"];
 equal2 (A "X") (A "N"); A "->"; B [kl_ "numeric-equal"; A "X"; A "N"]; A "where"; P [A "number?"; A "N"];
 equal2 (A "N") (A "X"); A "->"; B [kl_ "numeric-equal"; A "X"; A "N"]; A "where"; P [A "number?"; A "N"];
 equal2 (A "X") (B [A "Quote"; A "S"]); A "->"; B [cl_ "eq"; A "X"; B [A "Quote"; A "S"]];
   A "where"; P [A "="; cl_ "quote"; A "Quote"];
 equal2 (B [A "Quote"; A "S"]) (A "X"); A "->"; B [cl_ "eq"; A "X"; B [A "Quote"; A "S"]];
   A "where"; P [A "="; cl_ "quote"; A "Quote"];
 equal2 (A "X") (A "Y"); A "->"; B [kl_ "absequal"; A "X"; A "Y"];
 B [A "greater?"; A "X"; A "Y"]; A "->"; B [cl_ ">"; A "X"; A "Y"];
 B [A "greater-than-or-equal-to?"; A "X"; A "Y"]; A "->"; B [cl_ ">="; A "X"; A "Y"];
 B [A "less?"; A "X"; A "Y"]; A "->"; B [cl_ "<"; A "X"; A "Y"];
 B [A "less-than-or-equal-to?"; A "X"; A "Y"]; A "->"; B [cl_ "<="; A "X"; A "Y"];
 B [A "Quote"; A "true"]; A "->"; cl_ "t"; A "where"; is_ "Quote" "quote";
 B [A "Quote"; A "false"]; A "->"; cl_ "nil"; A "where"; is_ "Quote" "quote";
 A "Exp"; A "->"; B [A "true?"; A "Exp"]])
End

Definition expected_sequence_def:
 expected_sequence = P [A "define"; A "optimise-boolean-sequence";
 B [A "Last"]; A "->"; B [opt_ "Last"];
 B [A "First"; SBar; A "Rest"]; A "->"; B [A "First"; SBar; P [A "optimise-boolean-sequence"; A "Rest"]]]
End

Definition expected_emit_if_def:
 expected_emit_if = P [A "define"; A "emit-if";
 A "true"; A "Then"; A "_"; A "Scope"; A "->"; ce_ "Then";
 A "false"; A "_"; A "Else"; A "Scope"; A "->"; ce_ "Else";
 A "Test"; A "Then"; A "Else"; A "Scope";
 A "->"; B [cl_ "if"; P [A "optimise-boolean-check"; ce_ "Test"]; ce_ "Then"; ce_ "Else"]]
End

Definition reviewed_sysfuncs_def:
 reviewed_sysfuncs =
 ["define"; "->"; "if"; "true"; "false"; "where"; "and"; "="; "or"; "let";
  "cons?"; "string?"; "number?"; "empty?"; "null"; "not"; "fail";
  ">"; ">="; "<"; "<="; "_"]
End

Datatype:
 lowering_source = mk_lowering_source src src src src src (string list)
End

Definition ls_package_def:
 ls_package (mk_lowering_source a b c d e f) = a
End

Definition ls_emit_boolean_def:
 ls_emit_boolean (mk_lowering_source a b c d e f) = b
End

Definition ls_optimise_def:
 ls_optimise (mk_lowering_source a b c d e f) = c
End

Definition ls_sequence_def:
 ls_sequence (mk_lowering_source a b c d e f) = d
End

Definition ls_emit_if_def:
 ls_emit_if (mk_lowering_source a b c d e f) = e
End

Definition ls_sysfuncs_def:
 ls_sysfuncs (mk_lowering_source a b c d e f) = f
End

Definition mem_def:
 mem (s:string) (l:string list) = EXISTS (λx. s = x) l
End

Definition set_eqb_def:
 set_eqb a b = (EVERY (λx. mem x b) a /\ EVERY (λx. mem x a) b)
End

Definition admitted_lowering_def:
 admitted_lowering L =
   (src_eqb (ls_package L) expected_package /\
    src_eqb (ls_emit_boolean L) expected_emit_boolean /\
    src_eqb (ls_optimise L) expected_optimise /\
    src_eqb (ls_sequence L) expected_sequence /\
    src_eqb (ls_emit_if L) expected_emit_if /\
    set_eqb (ls_sysfuncs L) reviewed_sysfuncs)
End

Datatype:
 sv = VSym string | VStr string | VNum string | VObj num | VNil | VCons sv sv
End

Definition sv_eqb_def:
 (sv_eqb (VSym x) (VSym y) = (x = y)) /\
 (sv_eqb (VStr x) (VStr y) = (x = y)) /\
 (sv_eqb (VNum x) (VNum y) = (x = y)) /\
 (sv_eqb (VObj x) (VObj y) = (x = y)) /\
 (sv_eqb VNil VNil = T) /\
 (sv_eqb (VCons a b) (VCons c d) = (sv_eqb a c /\ sv_eqb b d)) /\
 (sv_eqb _ _ = F)
End

Definition upcase_ascii_def:
 upcase_ascii (c:char) =
   let n = ORD c in if 97 <= n /\ n <= 122 then CHR (n - 32) else c
End

Definition upcase_def:
 (upcase ([]:string) = []) /\
 (upcase (c::r) = upcase_ascii c :: upcase r)
End

Definition is_variable_def:
 is_variable (s:string) =
   case s of [] => F | c::r => (let n = ORD c in 65 <= n /\ n <= 90)
End

Definition repeated_h_def:
 (repeated_h (c:char) [] = F) /\
 (repeated_h c (a::r) =
    (case r of [b;d] => a = c /\ b = c /\ d = c
             | _ => a = c /\ repeated_h c r))
End

Definition sng_def:
 sng s = repeated_h #"_" s
End

Definition dbl_def:
 dbl s = repeated_h #"=" s
End

Definition internal_def:
 internal (p:string) (ext:string list) (s:string) =
   (~mem s ext /\ ~sng s /\ ~dbl s /\
    ~(mem s reviewed_sysfuncs \/ TAKE (LENGTH "lisp.") s = "lisp.") /\
    ~is_variable s /\ ~(TAKE (LENGTH "shen.") s = "shen.") /\
    ~(TAKE (LENGTH (p ++ ".")) s = p ++ "."))
End

Definition resolve_def:
 resolve p ext s = if internal p ext s then p ++ "." ++ s else s
End

Definition srcs_list_def:
 (srcs_list SNil = []) /\
 (srcs_list (SCons x r) = x :: srcs_list r)
End

Definition sym_of_def:
 sym_of x = case x of SSym s => SOME s | _ => NONE
End

Definition all_syms_def:
 (all_syms [] = SOME []) /\
 (all_syms (x::r) =
    (case (sym_of x,all_syms r) of
       (SOME s,SOME l) => SOME (s::l)
     | _ => NONE))
End

Definition package_of_def:
 package_of x =
   case x of
     SParen (SCons (SSym "package") (SCons (SSym p) (SCons (SBrack ext) SNil))) =>
       (case all_syms (srcs_list ext) of SOME l => SOME (p,l) | NONE => NONE)
   | _ => NONE
End

Datatype:
 pat = PVar string | PWild | PConst sv | PCons pat pat
End
Datatype:
 expr = EVar string | EConst sv | ECons expr expr | EApp string (expr list)
End
Datatype:
 clause = mk_clause (pat list) expr (expr option)
End
Definition c_pats_def:
 c_pats (mk_clause ps rhs g) = ps
End
Definition c_rhs_def:
 c_rhs (mk_clause ps rhs g) = rhs
End
Definition c_guard_def:
 c_guard (mk_clause ps rhs g) = g
End

Definition to_pat_def:
 (to_pat r (SSym s) =
    if s = "_" then SOME PWild
    else if is_variable s then SOME (PVar s) else SOME (PConst (VSym (r s)))) /\
 (to_pat r (SStr s) = SOME (PConst (VStr s))) /\
 (to_pat r (SBrack xs) = brack_pat r xs) /\
 (to_pat r _ = NONE) /\
 (brack_pat r SNil = SOME (PConst VNil)) /\
 (brack_pat r (SCons SBar (SCons t SNil)) = to_pat r t) /\
 (brack_pat r (SCons SBar _) = NONE) /\
 (brack_pat r (SCons x rest) =
   case (to_pat r x,brack_pat r rest) of
     (SOME p,SOME q) => SOME (PCons p q) | _ => NONE)
Termination
 WF_REL_TAC `measure (λz. case z of
   INL (r,x) => src_size x | INR (r,xs) => srcs_size xs)` >>
 simp [DB.fetch "-" "src_size_def"]
End

Definition to_expr_def:
 (to_expr r (SSym s) =
    if is_variable s then SOME (EVar s) else SOME (EConst (VSym (r s)))) /\
 (to_expr r (SStr s) = SOME (EConst (VStr s))) /\
 (to_expr r (SNum s) = SOME (EConst (VNum s))) /\
 (to_expr r SBar = NONE) /\
 (to_expr r (SParen (SCons (SSym f) args)) =
   if is_variable f then NONE else OPTION_MAP (EApp (r f)) (args_expr r args)) /\
 (to_expr r (SParen _) = NONE) /\
 (to_expr r (SBrack xs) = brack_expr r xs) /\
 (args_expr r SNil = SOME []) /\
 (args_expr r (SCons x rest) =
    case (to_expr r x,args_expr r rest) of
      (SOME e,SOME l) => SOME (e::l) | _ => NONE) /\
 (brack_expr r SNil = SOME (EConst VNil)) /\
 (brack_expr r (SCons SBar (SCons t SNil)) = to_expr r t) /\
 (brack_expr r (SCons SBar _) = NONE) /\
 (brack_expr r (SCons x rest) =
   case (to_expr r x,brack_expr r rest) of
     (SOME a,SOME b) => SOME (ECons a b) | _ => NONE)
Termination
 WF_REL_TAC `measure (λz. case z of
    INL (r,x) => src_size x
  | INR (INL (r,xs)) => srcs_size xs
  | INR (INR (r,xs)) => srcs_size xs)` >>
 simp [DB.fetch "-" "src_size_def"]
End

Definition parse_clauses_def:
 parse_clauses r xs acc =
   case xs of
     [] => if acc = [] then SOME [] else NONE
   | p::rest =>
     if p = SSym "->" /\ rest <> [] then
       (case rest of [] => NONE | rhs::tail =>
         if 2 <= LENGTH tail /\ HD tail = SSym "where" then
           (case (to_expr r rhs,to_expr r (EL 1 tail),parse_clauses r (DROP 2 tail) []) of
              (SOME e,SOME ge,SOME cs) => SOME (mk_clause (REVERSE acc) e (SOME ge)::cs)
            | _ => NONE)
         else (case (to_expr r rhs,parse_clauses r tail []) of
                 (SOME e,SOME cs) => SOME (mk_clause (REVERSE acc) e NONE::cs)
               | _ => NONE))
     else if p = SSym "<-" then NONE
     else (case to_pat r p of SOME q => parse_clauses r rest (q::acc) | NONE => NONE)
Termination
 WF_REL_TAC `measure (λ(r,xs,acc). LENGTH xs)` >> simp [] >> decide_tac
End

Definition same_arity_def:
 (same_arity [] = F) /\
 (same_arity (c::rest) = EVERY (λd. LENGTH (c_pats d) = LENGTH (c_pats c)) rest)
End
Definition define_of_def:
 define_of r x =
   case x of
     SParen (SCons (SSym "define") (SCons (SSym n) rest)) =>
       (case parse_clauses r (srcs_list rest) [] of
          SOME cs => if same_arity cs then SOME (r n,cs) else NONE
        | NONE => NONE)
   | _ => NONE
End
val _ = type_abbrev ("defs", ``:(string # clause list) list``);
Definition OPT_def:
 OPT = "shen-cl.optimise-boolean-check"
End
Definition SEQ_def:
 SEQ = "shen-cl.optimise-boolean-sequence"
End
Definition EMIT_IF_def:
 EMIT_IF = "shen-cl.emit-if"
End
Definition EMIT_BOOL_def:
 EMIT_BOOL = "shen-cl.emit-boolean"
End
Definition CE_def:
 CE = "shen-cl.compile-expression"
End
Definition compile_lowering_def:
 compile_lowering L =
   case package_of (ls_package L) of
     SOME (p,ext) =>
       (let r = resolve p ext in
        case (define_of r (ls_emit_boolean L),define_of r (ls_optimise L),
              define_of r (ls_sequence L),define_of r (ls_emit_if L)) of
          (SOME d1,SOME d2,SOME d3,SOME d4) =>
            if FST d1 = EMIT_BOOL /\ FST d2 = OPT /\ FST d3 = SEQ /\ FST d4 = EMIT_IF
            then SOME [d1;d2;d3;d4] else NONE
        | _ => NONE)
   | NONE => NONE
End
Definition expected_lowering_def:
 expected_lowering = mk_lowering_source expected_package expected_emit_boolean
   expected_optimise expected_sequence expected_emit_if reviewed_sysfuncs
End
Definition expected_defs_def:
 expected_defs = case compile_lowering expected_lowering of SOME d => d | NONE => []
End
Definition lowering_defs_def:
 lowering_defs L = case compile_lowering L of SOME d => d | NONE => []
End

Datatype:
 lres = LOk sv | LNoMatch | LUnsupported | LFuel
End
val _ = type_abbrev ("binding", ``:(string # sv) list``);

Definition lookup_def:
 (lookup (x:string) ([]:binding) = NONE) /\
 (lookup x ((y,v)::r) = if x = y then SOME v else lookup x r)
End
Definition assoc_def:
 (assoc (x:string) ([]:(string # 'a) list) = NONE) /\
 (assoc x ((y,v)::r) = if x = y then SOME v else assoc x r)
End
Definition plain_def:
 (plain (VNum n) = F) /\
 (plain (VObj n) = F) /\
 (plain (VCons a b) = (plain a /\ plain b)) /\
 (plain _ = T)
End
Datatype:
 mres = MOk ((string # sv) list) | MNo | MUnsup
End
Definition match_pat_def:
 (match_pat PWild v s = MOk s) /\
 (match_pat (PVar x) v s =
    case lookup x s of
      NONE => MOk ((x,v)::s)
    | SOME w => if sv_eqb w v then MOk s else if plain w /\ plain v then MNo else MUnsup) /\
 (match_pat (PConst c) v s = if sv_eqb c v then MOk s else MNo) /\
 (match_pat (PCons p q) v s =
    case v of
      VCons a b => (case match_pat p a s of MOk s' => match_pat q b s' | m => m)
    | _ => MNo)
Termination
 WF_REL_TAC `measure (λ(p,v,s). pat_size p)` >> simp [DB.fetch "-" "pat_size_def"]
End
Definition match_pats_def:
 (match_pats [] [] s = MOk s) /\
 (match_pats (p::ps) (v::vs) s =
    case match_pat p v s of MOk s' => match_pats ps vs s' | m => m) /\
 (match_pats _ _ s = MUnsup)
End
Definition shen_bool_def:
 shen_bool b = if b then VSym "true" else VSym "false"
End
Definition is_true_def:
 is_true v = sv_eqb v (VSym "true")
End
Definition is_false_def:
 is_false v = sv_eqb v (VSym "false")
End
Definition symbolic_def:
 symbolic v = case v of VSym _ => T | VNil => T | _ => F
End
Definition is_str_def:
 is_str v = case v of VStr _ => T | _ => F
End
Definition is_num_def:
 is_num v = case v of VNum _ => T | _ => F
End
Definition cl_sym_def:
 cl_sym s = let u = upcase s in if u = "NIL" then VNil else VSym u
End
Definition apply_builtin_def:
 apply_builtin call f vals =
   if f = "shen-cl.cl" then (case vals of [VSym s] => LOk (cl_sym s) | _ => LUnsupported)
   else if f = "shen-cl.kl" then (case vals of [v] => LOk v | _ => LUnsupported)
   else if f = "=" then
     (case vals of
        [a;b] => if sv_eqb a b then LOk (VSym "true")
                 else if symbolic a \/ symbolic b then LOk (VSym "false") else LUnsupported
      | _ => LUnsupported)
   else if f = "string?" then (case vals of [v] => LOk (shen_bool (is_str v)) | _ => LUnsupported)
   else if f = "number?" then (case vals of [v] => LOk (shen_bool (is_num v)) | _ => LUnsupported)
   else call f vals
End
Definition eval_expr_def:
 (eval_expr call s (EVar x) =
    case lookup x s of SOME v => LOk v | NONE => LUnsupported) /\
 (eval_expr call s (EConst v) = LOk v) /\
 (eval_expr call s (ECons a b) =
    case eval_expr call s a of
      LOk x => (case eval_expr call s b of LOk y => LOk (VCons x y) | r => r)
    | r => r) /\
 (eval_expr call s (EApp f args) =
    if f = "and" \/ f = "or" then
      (case args of
         [a;b] =>
           (case eval_expr call s a of
              LOk x =>
                if is_true x then
                  (if f = "or" then LOk x else
                     case eval_expr call s b of
                       LOk y => if is_true y \/ is_false y then LOk y else LUnsupported
                     | r => r)
                else if is_false x then
                  (if f = "and" then LOk x else
                     case eval_expr call s b of
                       LOk y => if is_true y \/ is_false y then LOk y else LUnsupported
                     | r => r)
                else LUnsupported
            | r => r)
       | _ => LUnsupported)
    else case eval_expr_args call s args of
           INL vals => apply_builtin call f vals
         | INR x => x) /\
 (eval_expr_args call s [] = INL []) /\
 (eval_expr_args call s (a::r) =
    case eval_expr call s a of
      LOk v => (case eval_expr_args call s r of INL vs => INL (v::vs) | INR x => INR x)
    | x => INR x)
Termination
 WF_REL_TAC `measure (λz. case z of INL (call,s,e) => expr_size e
                                  | INR (call,s,es) => expr1_size es)` >>
 simp [DB.fetch "-" "expr_size_def"]
End
Definition apply_clauses_def:
 (apply_clauses call [] vals = LNoMatch) /\
 (apply_clauses call (c::rest) vals =
    case match_pats (c_pats c) vals [] of
      MNo => apply_clauses call rest vals
    | MUnsup => LUnsupported
    | MOk s =>
        (case c_guard c of
           NONE => eval_expr call s (c_rhs c)
         | SOME g =>
             (case eval_expr call s g of
                LOk v => if is_true v then eval_expr call s (c_rhs c)
                         else if is_false v then apply_clauses call rest vals else LUnsupported
              | x => x)))
End
Definition run_def:
 (run 0 D ce f vals = LFuel) /\
 (run (SUC n) D ce f vals =
    case assoc f D of
      SOME cs => apply_clauses
        (λg vs. if g = CE then (case vs of [a;b] => ce a b | _ => LUnsupported)
                else run n D ce g vs) cs vals
    | NONE => LUnsupported)
Termination
 WF_REL_TAC `measure (λ(n,D,ce,f,vals). n)` >> simp []
End
Definition guard_holds_def:
 guard_holds call s g =
   case g of NONE => T | SOME e => (?v. eval_expr call s e = LOk v /\ is_true v = T)
End
Definition opt_clauses_def:
 opt_clauses = case assoc OPT expected_defs of SOME cs => cs | NONE => []
End
Definition seq_clauses_def:
 seq_clauses = case assoc SEQ expected_defs of SOME cs => cs | NONE => []
End
Definition emit_if_clauses_def:
 emit_if_clauses = case assoc EMIT_IF expected_defs of SOME cs => cs | NONE => []
End
Definition emit_boolean_clauses_def:
 emit_boolean_clauses = case assoc EMIT_BOOL expected_defs of SOME cs => cs | NONE => []
End
Definition f2_def:
 f2 h a = VCons (VSym h) (VCons a VNil)
End
Definition f3_def:
 f3 h a b = VCons (VSym h) (VCons a (VCons b VNil))
End
Definition f4_def:
 f4 h a b c = VCons (VSym h) (VCons a (VCons b (VCons c VNil)))
End
Definition TRUEP_def:
 TRUEP = "shen-cl.true?"
End
Definition EQUALP_def:
 EQUALP = "shen-cl.equal?"
End
Definition fn_heads_def:
 fn_heads = [TRUEP; "CONSP"; "STRINGP"; "NUMBERP"; "NULL"; "NOT"; "EQ"; "EQUAL";
   ">"; ">="; "<"; "<="; "cons?"; "string?"; "number?"; "empty?"; "not"; EQUALP;
   "shen-cl.absequal"; "shen-cl.numeric-equal"; "shen-cl.greater?";
   "shen-cl.greater-than-or-equal-to?"; "shen-cl.less?"; "shen-cl.less-than-or-equal-to?"; "fail"]
End
Definition special_heads_def:
 special_heads = ["QUOTE"; "IF"; "PROGN"; "LET"; "LET*"; "AND"; "OR"; "and"; "or"]
End
Definition is_fn_def:
 is_fn h = mem h fn_heads
End
Definition is_special_def:
 is_special h = mem h special_heads
End

Datatype:
 out = Ok sv 'a | Raise sv 'a | BoolErr sv 'a
End
Datatype:
 outl = LOkL (sv list) 'a | LAb ('a out)
End
Datatype:
 bres = BOk ((string # sv) list) 'a | BAb ('a out)
End

Definition abrupt_def:
 abrupt result = (case result of Ok _ _ => F | _ => T)
End

Definition guard_result_def:
 guard_result v s =
   if is_true v then Ok (VSym "T") s else if is_false v then Ok VNil s else BoolErr v s
End

Definition apply_fn_def:
 apply_fn (prim:string -> sv list -> 'a -> 'a out -> bool) f vs s result =
   (if f = TRUEP then (case vs of [v] => result = guard_result v s | _ => F)
    else prim f vs s result)
End

Definition sbool_def:
 sbool result =
   (case result of Ok v s => (if is_true v \/ is_false v then Ok v s else BoolErr v s)
                 | rest => rest)
End

Inductive ev:
 (!prim other e s.
    ev prim other e VNil s (Ok VNil s)) /\
 (!prim other e x s.
    ev prim other e (VStr x) s (Ok (VStr x) s)) /\
 (!prim other e x s.
    ev prim other e (VNum x) s (Ok (VNum x) s)) /\
 (!prim other e n s.
    ev prim other e (VObj n) s (Ok (VObj n) s)) /\
 (!prim other e s.
    ev prim other e (VSym "T") s (Ok (VSym "T") s)) /\
 (!prim other e x v s.
    x <> "T" /\
    lookup x e = SOME v ==>
    ev prim other e (VSym x) s (Ok v s)) /\
 (!prim other e x s result.
    x <> "T" /\
    lookup x e = NONE /\
    other e (VSym x) s result ==>
    ev prim other e (VSym x) s result) /\
 (!prim other e d s.
    ev prim other e (f2 "QUOTE" d) s (Ok d s)) /\
 (!prim other e c a b s v s1 result.
    ev prim other e c s (Ok v s1) /\
    v <> VNil /\
    ev prim other e a s1 result ==>
    ev prim other e (f4 "IF" c a b) s result) /\
 (!prim other e c a b s s1 result.
    ev prim other e c s (Ok VNil s1) /\
    ev prim other e b s1 result ==>
    ev prim other e (f4 "IF" c a b) s result) /\
 (!prim other e c a b s result.
    ev prim other e c s result /\
    abrupt result ==>
    ev prim other e (f4 "IF" c a b) s result) /\
 (!prim other e fs s result.
    ev_seq prim other e fs s result ==>
    ev prim other e (VCons (VSym "PROGN") fs) s result) /\
 (!prim other e bs body s acc s1 result.
    ev_binds prim other F e [] bs s (BOk acc s1) /\
    ev_seq prim other (acc ++ e) body s1 result ==>
    ev prim other e (VCons (VSym "LET") (VCons bs body)) s result) /\
 (!prim other e bs body s result.
    ev_binds prim other F e [] bs s (BAb result) ==>
    ev prim other e (VCons (VSym "LET") (VCons bs body)) s result) /\
 (!prim other e bs body s acc s1 result.
    ev_binds prim other T e [] bs s (BOk acc s1) /\
    ev_seq prim other (acc ++ e) body s1 result ==>
    ev prim other e (VCons (VSym "LET*") (VCons bs body)) s result) /\
 (!prim other e bs body s result.
    ev_binds prim other T e [] bs s (BAb result) ==>
    ev prim other e (VCons (VSym "LET*") (VCons bs body)) s result) /\
 (!prim other e s.
    ev prim other e (VCons (VSym "AND") VNil) s (Ok (VSym "T") s)) /\
 (!prim other e a s result.
    ev prim other e a s result ==>
    ev prim other e (f2 "AND" a) s result) /\
 (!prim other e a b r s v s1 result.
    ev prim other e a s (Ok v s1) /\
    v <> VNil /\
    ev prim other e (VCons (VSym "AND") (VCons b r)) s1 result ==>
    ev prim other e (VCons (VSym "AND") (VCons a (VCons b r))) s result) /\
 (!prim other e a b r s s1.
    ev prim other e a s (Ok VNil s1) ==>
    ev prim other e (VCons (VSym "AND") (VCons a (VCons b r))) s (Ok VNil s1)) /\
 (!prim other e a b r s result.
    ev prim other e a s result /\
    abrupt result ==>
    ev prim other e (VCons (VSym "AND") (VCons a (VCons b r))) s result) /\
 (!prim other e s.
    ev prim other e (VCons (VSym "OR") VNil) s (Ok VNil s)) /\
 (!prim other e a s result.
    ev prim other e a s result ==>
    ev prim other e (f2 "OR" a) s result) /\
 (!prim other e a b r s v s1.
    ev prim other e a s (Ok v s1) /\
    v <> VNil ==>
    ev prim other e (VCons (VSym "OR") (VCons a (VCons b r))) s (Ok v s1)) /\
 (!prim other e a b r s s1 result.
    ev prim other e a s (Ok VNil s1) /\
    ev prim other e (VCons (VSym "OR") (VCons b r)) s1 result ==>
    ev prim other e (VCons (VSym "OR") (VCons a (VCons b r))) s result) /\
 (!prim other e a b r s result.
    ev prim other e a s result /\
    abrupt result ==>
    ev prim other e (VCons (VSym "OR") (VCons a (VCons b r))) s result) /\
 (!prim other e x y s s1 result.
    ev prim other e x s (Ok (VSym "true") s1) /\
    ev prim other e y s1 result ==>
    ev prim other e (f3 "and" x y) s (sbool result)) /\
 (!prim other e x y s s1.
    ev prim other e x s (Ok (VSym "false") s1) ==>
    ev prim other e (f3 "and" x y) s (Ok (VSym "false") s1)) /\
 (!prim other e x y s v s1.
    ev prim other e x s (Ok v s1) /\
    is_true v = F /\
    is_false v = F ==>
    ev prim other e (f3 "and" x y) s (BoolErr v s1)) /\
 (!prim other e x y s result.
    ev prim other e x s result /\
    abrupt result ==>
    ev prim other e (f3 "and" x y) s result) /\
 (!prim other e x y s s1.
    ev prim other e x s (Ok (VSym "true") s1) ==>
    ev prim other e (f3 "or" x y) s (Ok (VSym "true") s1)) /\
 (!prim other e x y s s1 result.
    ev prim other e x s (Ok (VSym "false") s1) /\
    ev prim other e y s1 result ==>
    ev prim other e (f3 "or" x y) s (sbool result)) /\
 (!prim other e x y s v s1.
    ev prim other e x s (Ok v s1) /\
    is_true v = F /\
    is_false v = F ==>
    ev prim other e (f3 "or" x y) s (BoolErr v s1)) /\
 (!prim other e x y s result.
    ev prim other e x s result /\
    abrupt result ==>
    ev prim other e (f3 "or" x y) s result) /\
 (!prim other e f args s vs s1 result.
    is_fn f = T /\
    ev_list prim other e args s (LOkL vs s1) /\
    apply_fn prim f vs s1 result ==>
    ev prim other e (VCons (VSym f) args) s result) /\
 (!prim other e f args s result.
    is_fn f = T /\
    ev_list prim other e args s (LAb result) ==>
    ev prim other e (VCons (VSym f) args) s result) /\
 (!prim other e h args s result.
    is_fn h = F /\
    is_special h = F /\
    other e (VCons (VSym h) args) s result ==>
    ev prim other e (VCons (VSym h) args) s result) /\
 (!prim other e a args s result.
    (!h. a <> VSym h) /\
    other e (VCons a args) s result ==>
    ev prim other e (VCons a args) s result) /\
 (!prim other e s.
    ev_seq prim other e VNil s (Ok VNil s)) /\
 (!prim other e a s result.
    ev prim other e a s result ==>
    ev_seq prim other e (VCons a VNil) s result) /\
 (!prim other e a b r s v s1 result.
    ev prim other e a s (Ok v s1) /\
    ev_seq prim other e (VCons b r) s1 result ==>
    ev_seq prim other e (VCons a (VCons b r)) s result) /\
 (!prim other e a b r s result.
    ev prim other e a s result /\
    abrupt result ==>
    ev_seq prim other e (VCons a (VCons b r)) s result) /\
 (!prim other e s.
    ev_list prim other e VNil s (LOkL [] s)) /\
 (!prim other e a r s v s1 vs s2.
    ev prim other e a s (Ok v s1) /\
    ev_list prim other e r s1 (LOkL vs s2) ==>
    ev_list prim other e (VCons a r) s (LOkL (v :: vs) s2)) /\
 (!prim other e a r s result.
    ev prim other e a s result /\
    abrupt result ==>
    ev_list prim other e (VCons a r) s (LAb result)) /\
 (!prim other e a r s v s1 result.
    ev prim other e a s (Ok v s1) /\
    ev_list prim other e r s1 (LAb result) ==>
    ev_list prim other e (VCons a r) s (LAb result)) /\
 (!prim other k e acc s.
    ev_binds prim other k e acc VNil s (BOk acc s)) /\
 (!prim other k e acc x init r s v s1 res.
    x <> "T" /\
    ev prim other (if k then (acc ++ e) else e) init s (Ok v s1) /\
    ev_binds prim other k e ((x, v) :: acc) r s1 res ==>
    ev_binds prim other k e acc (VCons (VCons (VSym x) (VCons init VNil)) r) s res) /\
 (!prim other k e acc x init r s result.
    x <> "T" /\
    ev prim other (if k then (acc ++ e) else e) init s result /\
    abrupt result ==>
    ev_binds prim other k e acc (VCons (VCons (VSym x) (VCons init VNil)) r) s (BAb result))
End

Datatype:
 tobs = TT 'a | TF 'a | TR sv 'a | TB sv 'a
End

Definition cl_test_def:
 cl_test result =
   (case result of
      Ok v s => (case v of VNil => TF s | _ => TT s)
    | Raise x s => TR x s
    | BoolErr v s => TB v s)
End

Definition shen_test_def:
 shen_test result =
   (case result of
      Ok v s => (if is_true v then TT s else if is_false v then TF s else TB v s)
    | Raise x s => TR x s
    | BoolErr v s => TB v s)
End

Definition Obs_def:
 Obs prim other (test:'a out -> 'a tobs) e x s t =
   (?result. ev prim other e x s result /\ test result = t)
End

Definition CLT_def:
 CLT prim other = Obs prim other cl_test
End

Definition SHT_def:
 SHT prim other = Obs prim other shen_test
End

Definition OptEquiv_def:
 OptEquiv prim other x y =
   (!e s t. SHT prim other e x s t <=> CLT prim other e y s t)
End

Definition SeqEquiv_def:
 SeqEquiv prim other xs ys =
   (!e s t. (?result. ev_seq prim other e xs s result /\ shen_test result = t) <=>
            (?result. ev_seq prim other e ys s result /\ cl_test result = t))
End

Definition pure_lit_def:
 pure_lit prim other a d <=>
   !e s res. ev prim other e a s res <=> res = Ok d s
End

Definition args_refine_def:
 args_refine (prim:string -> sv list -> 'a -> 'a out -> bool) f xs g ys <=>
   !s t. (?res. prim f xs s res /\ shen_test res = t) <=>
         (?res. prim g ys s res /\ cl_test res = t)
End

Definition pred_refines_def:
 pred_refines prim f g <=> !vs. args_refine prim f vs g vs
End

Definition not_tt_def:
 not_tt t = (case t of TT _ => F | _ => T)
End

Definition not_tf_def:
 not_tf t = (case t of TF _ => F | _ => T)
End

Definition neg_def:
 neg t = (case t of TT s => TF s | TF s => TT s | _ => t)
End

Definition shen_not_result_def:
 shen_not_result v (s:'a) =
   if is_true v then Ok (VSym "false") s
   else if is_false v then Ok (VSym "true") s else BoolErr v s
End

Definition cl_not_result_def:
 cl_not_result v (s:'a) = Ok (case v of VNil => VSym "T" | _ => VNil) s
End

Definition primitive_contracts_def:
 primitive_contracts prim <=>
   (!v. args_refine prim "cons?" [v] "CONSP" [v]) /\
   (!v. args_refine prim "string?" [v] "STRINGP" [v]) /\
   (!v. args_refine prim "number?" [v] "NUMBERP" [v]) /\
   (!v. args_refine prim "empty?" [v] "NULL" [v]) /\
   (!v w. args_refine prim "shen-cl.greater?" [v;w] ">" [v;w]) /\
   (!v w. args_refine prim "shen-cl.greater-than-or-equal-to?" [v;w] ">=" [v;w]) /\
   (!v w. args_refine prim "shen-cl.less?" [v;w] "<" [v;w]) /\
   (!v w. args_refine prim "shen-cl.less-than-or-equal-to?" [v;w] "<=" [v;w]) /\
   (!v w. args_refine prim EQUALP [v;w] "shen-cl.absequal" [v;w]) /\
   (!v s res. prim "not" [v] s res <=> res = shen_not_result v s) /\
   (!v s res. prim "NOT" [v] s res <=> res = cl_not_result v s) /\
   (!v. args_refine prim EQUALP [v;VNil] "NULL" [v]) /\
   (!v. args_refine prim EQUALP [VNil;v] "NULL" [v]) /\
   (!s a s1. prim "fail" [] s (Ok a s1) ==> !v.
      args_refine prim EQUALP [a;v] "EQ" [a;v] /\
      args_refine prim EQUALP [v;a] "EQ" [v;a]) /\
   (!x v. args_refine prim EQUALP [VStr x;v] "EQUAL" [VStr x;v] /\
          args_refine prim EQUALP [v;VStr x] "EQUAL" [v;VStr x]) /\
   (!n v. args_refine prim EQUALP [v;VNum n] "shen-cl.numeric-equal" [v;VNum n] /\
          args_refine prim EQUALP [VNum n;v] "shen-cl.numeric-equal" [v;VNum n]) /\
   (!d v. symbolic d = T ==>
      args_refine prim EQUALP [v;d] "EQ" [v;d] /\
      args_refine prim EQUALP [d;v] "EQ" [v;d])
End

Definition quoted_ok_def:
 quoted_ok a =
   case a of
     VCons (VSym q) (VCons d VNil) => if q = "QUOTE" then symbolic d else T
   | _ => T
End

Definition qlocal_def:
 qlocal v =
   case v of
     VCons (VSym f) (VCons a (VCons b VNil)) =>
       if f = EQUALP then quoted_ok a /\ quoted_ok b else T
   | _ => T
End

Definition qsafe_def:
 (qsafe (VCons a b) = (qlocal (VCons a b) /\ qsafe a /\ qsafe b)) /\
 (qsafe _ = T)
End

Definition callf_def:
 callf n ce g vs =
   if g = CE then (case vs of [a;b] => ce a b | _ => LUnsupported)
   else buriCLLowering$run n expected_defs ce g vs
End

Definition fill_def:
 (fill (PVar x) s = (case buriCLLowering$lookup x s of SOME w => w | NONE => VNil)) /\
 (fill PWild s = VNil) /\
 (fill (PConst c) s = c) /\
 (fill (PCons a b) s = VCons (fill a s) (fill b s))
End

Definition no_wild_def:
 (no_wild PWild = F) /\
 (no_wild (PCons a b) = (no_wild a /\ no_wild b)) /\
 (no_wild _ = T)
End

Definition pvars_def:
 (pvars (PVar x) = [x]) /\
 (pvars (PCons a b) = pvars a ++ pvars b) /\
 (pvars _ = [])
End

Definition seq_ok_def:
 seq_ok prim other v r <=>
   (?a b. v = VCons a b) /\ (?c d. r = VCons c d) /\ SeqEquiv prim other v r
End

Definition shen_if_def:
 shen_if prim other e c a b s res <=>
   (?s1. SHT prim other e c s (TT s1) /\ ev prim other e a s1 res) \/
   (?s1. SHT prim other e c s (TF s1) /\ ev prim other e b s1 res) \/
   (?x s1. SHT prim other e c s (TR x s1) /\ res = Raise x s1) \/
   (?v s1. SHT prim other e c s (TB v s1) /\ res = BoolErr v s1)
End

Definition guard_abs_def:
 guard_abs v =
   if is_true v then buriCLPortGuard$ShenTrue
   else if is_false v then buriCLPortGuard$ShenFalse
   else case v of
     VNil => buriCLPortGuard$HostNil
   | VSym x => if x = "T" then buriCLPortGuard$HostTrue else buriCLPortGuard$Other 0
   | _ => buriCLPortGuard$Other 0
End

Definition guard_out_def:
 guard_out v (s:'a) r =
   case r of
     buriCLPortGuard$Returned buriCLPortGuard$HostTrue => Ok (VSym "T") s
   | buriCLPortGuard$Returned buriCLPortGuard$HostNil => Ok VNil s
   | _ => BoolErr v s
End

Definition mbool_def:
 mbool b = if b then VSym "true" else VSym "false"
End

Definition hbool_def:
 hbool b = if b then VSym "T" else VNil
End

Definition is_cons_def:
 is_cons v = (case v of VCons _ _ => T | _ => F)
End

Definition is_nil_def:
 is_nil v = (case v of VNil => T | _ => F)
End

Definition meq_def:
 meq a b = if symbolic a \/ symbolic b then sv_eqb a b
           else (case (a,b) of (VObj n,VObj m) => n = m | _ => F)
End

Definition cl_string_ltb_def:
 (cl_string_ltb [] ys = (ys <> [])) /\
 (cl_string_ltb (x::xs) [] = F) /\
 (cl_string_ltb (x::xs) (y::ys) =
   if x = y then cl_string_ltb xs ys else ORD x < ORD y)
End

Definition mcmp_def:
 mcmp f x y =
   if f = "gt" then cl_string_ltb y x
   else if f = "ge" then ~cl_string_ltb x y
   else if f = "lt" then cl_string_ltb x y
   else ~cl_string_ltb y x
End

Definition cmp_kind_def:
 cmp_kind f =
 if f = "shen-cl.greater?" then SOME ("gt", T) else if f = ">" then SOME ("gt", F)
 else if f = "shen-cl.greater-than-or-equal-to?" then SOME ("ge", T) else if f = ">=" then SOME ("ge", F)
 else if f = "shen-cl.less?" then SOME ("lt", T) else if f = "<" then SOME ("lt", F)
 else if f = "shen-cl.less-than-or-equal-to?" then SOME ("le", T) else if f = "<=" then SOME ("le", F)
 else NONE
End

Definition pred1_def:
 pred1 f =
 if f = "cons?" then SOME (is_cons, T) else if f = "CONSP" then SOME (is_cons, F)
 else if f = "string?" then SOME (is_str, T) else if f = "STRINGP" then SOME (is_str, F)
 else if f = "number?" then SOME (is_num, T) else if f = "NUMBERP" then SOME (is_num, F)
 else if f = "empty?" then SOME (is_nil, T) else if f = "NULL" then SOME (is_nil, F)
 else NONE
End

Definition res_def:
 res shen b = Ok (if shen then mbool b else hbool b) ()
End

Definition model_fn_def:
 model_fn f vs =
   case vs of
     [] => if f = "fail" then SOME (Ok (VSym "shen.fail!") ()) else NONE
   | [v] => (case pred1 f of
       SOME (p,shen) => SOME (res shen (p v))
     | NONE => if f = "not" then SOME (shen_not_result v ())
               else if f = "NOT" then SOME (cl_not_result v ()) else NONE)
   | [a;b] =>
       if f = EQUALP then SOME (res T (sv_eqb a b))
       else if f = "shen-cl.absequal" then SOME (res F (sv_eqb a b))
       else if f = "EQUAL" then SOME (res F (sv_eqb a b))
       else if f = "EQ" then SOME (res F (meq a b))
       else if f = "shen-cl.numeric-equal" then SOME (res F (is_num a /\ sv_eqb a b))
       else (case cmp_kind f of
          SOME (k,shen) => (case (a,b) of
             (VNum x,VNum y) => SOME (res shen (mcmp k x y))
           | _ => SOME (Raise (VObj 0) ()))
        | NONE => NONE)
   | _ => NONE
End

Definition model_prim_def:
 model_prim f vs (s:unit) result <=> model_fn f vs = SOME result
End

val goals = [
("src_ind2", ``!P P0.
   (!s. P (SSym s)) ==> (!s. P (SStr s)) ==> (!s. P (SNum s)) ==> P SBar ==>
   (!xs. P0 xs ==> P (SParen xs)) ==> (!xs. P0 xs ==> P (SBrack xs)) ==>
   P0 SNil ==> (!x. P x ==> !xs. P0 xs ==> P0 (SCons x xs)) ==> !s. P s``),
 ("srcs_ind2", ``!P P0.
   (!s. P (SSym s)) ==> (!s. P (SStr s)) ==> (!s. P (SNum s)) ==> P SBar ==>
   (!xs. P0 xs ==> P (SParen xs)) ==> (!xs. P0 xs ==> P (SBrack xs)) ==>
   P0 SNil ==> (!x. P x ==> !xs. P0 xs ==> P0 (SCons x xs)) ==> !s. P0 s``),
 ("src_eqb_sound", ``!a b. src_eqb a b = T ==> a = b``),
 ("lowering_admission_exact", ``!L. admitted_lowering L = T ==>
   ls_package L = expected_package /\ ls_emit_boolean L = expected_emit_boolean /\
   ls_optimise L = expected_optimise /\ ls_sequence L = expected_sequence /\
   ls_emit_if L = expected_emit_if``),
 ("sv_eqb_eq", ``!a b. (sv_eqb a b = T) <=> (a = b)``),
 ("compile_expected", ``compile_lowering expected_lowering = SOME expected_defs``),
 ("admitted_defs", ``!L. admitted_lowering L = T ==> lowering_defs L = expected_defs``),
 ("apply_clauses_sound", ``!call cs vals r.
   apply_clauses call cs vals = LOk r ==>
   ?c s. MEM c cs /\ match_pats (c_pats c) vals [] = MOk s /\
         guard_holds call s (c_guard c) /\ eval_expr call s (c_rhs c) = LOk r``),
("assoc_opt", ``assoc OPT expected_defs = SOME opt_clauses``),
 ("assoc_seq", ``assoc SEQ expected_defs = SOME seq_clauses``),
 ("assoc_emit_if", ``assoc EMIT_IF expected_defs = SOME emit_if_clauses``),
 ("assoc_emit_boolean", ``assoc EMIT_BOOL expected_defs = SOME emit_boolean_clauses``),
 ("abrupt_tests", ``!(result:'a out). abrupt result ==> shen_test result = cl_test result``),
 ("list_ab", ``!prim other e a (s:'a) r. ev_list prim other e a s r ==>
    !result. r = LAb result ==> abrupt result``),
 ("binds_ab", ``!prim other k e acc a (s:'a) r. ev_binds prim other k e acc a s r ==>
    !result. r = BAb result ==> abrupt result``),
 ("obs_if", ``!prim other test e c a b (s:'a) t.
    Obs prim other test e (f4 "IF" c a b) s t <=>
    (?v s1. ev prim other e c s (Ok v s1) /\ v <> VNil /\ Obs prim other test e a s1 t) \/
    (?s1. ev prim other e c s (Ok VNil s1) /\ Obs prim other test e b s1 t) \/
    (?result. ev prim other e c s result /\ abrupt result /\ test result = t)``),
("obs_cl_if", ``!prim other e c a b (s:'a) $outcome.
   ev prim other e (f4 "IF" c a b) s $outcome <=>
   (?s1. CLT prim other e c s (TT s1) /\ ev prim other e a s1 $outcome) \/
   (?s1. CLT prim other e c s (TF s1) /\ ev prim other e b s1 $outcome) \/
   (?x s1. CLT prim other e c s (TR x s1) /\ $outcome = Raise x s1) \/
   (?v s1. CLT prim other e c s (TB v s1) /\ $outcome = BoolErr v s1)``),
 ("seq_one_iff", ``!prim other e a (s:'a) $outcome.
   ev_seq prim other e (VCons a VNil) s $outcome <=> ev prim other e a s $outcome``),
 ("seq_cons_iff", ``!prim other e a b r (s:'a) $outcome.
   ev_seq prim other e (VCons a (VCons b r)) s $outcome <=>
   (?v s1. ev prim other e a s (Ok v s1) /\ ev_seq prim other e (VCons b r) s1 $outcome) \/
   (ev prim other e a s $outcome /\ abrupt $outcome)``),
 ("obs_progn", ``!prim other test e fs (s:'a) t.
   Obs prim other test e (VCons (VSym "PROGN") fs) s t <=>
   ? $outcome. ev_seq prim other e fs s $outcome /\ test $outcome = t``),
 ("obs_let", ``!prim other test k e bs body (s:'a) t.
   Obs prim other test e (f3 (if k then "LET*" else "LET") bs body) s t <=>
   (?acc s1. ev_binds prim other k e [] bs s (BOk acc s1) /\ Obs prim other test (acc ++ e) body s1 t) \/
   (? $outcome. ev_binds prim other k e [] bs s (BAb $outcome) /\ test $outcome = t)``),
 ("obs_call", ``!prim other test e f args (s:'a) t. is_fn f = T ==>
   (Obs prim other test e (VCons (VSym f) args) s t <=>
    (?vs s1 $outcome. ev_list prim other e args s (LOkL vs s1) /\ apply_fn prim f vs s1 $outcome /\ test $outcome = t) \/
    (? $outcome. ev_list prim other e args s (LAb $outcome) /\ test $outcome = t))``),
 ("list0_iff", ``!prim other e (s:'a) r.
   ev_list prim other e VNil s r <=> r = LOkL [] s``),
 ("list1_iff", ``!prim other e a (s:'a) r.
   ev_list prim other e (VCons a VNil) s r <=>
   (?v s1. ev prim other e a s (Ok v s1) /\ r = LOkL [v] s1) \/
   (? $outcome. ev prim other e a s $outcome /\ abrupt $outcome /\ r = LAb $outcome)``),
("list2_iff", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other e a b s r.
    ev_list prim other e (VCons a (VCons b VNil)) s r <=>
    (?v s1 w s2. ev prim other e a s (Ok v s1) /\ ev prim other e b s1 (Ok w s2) /\ r = LOkL [v; w] s2) \/
    (?result. ev prim other e a s result /\ abrupt result /\ r = LAb result) \/
    (?v s1 result. ev prim other e a s (Ok v s1) /\ ev prim other e b s1 result /\ abrupt result /\ r = LAb result)``),
 ("pure_quote", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other d.
    pure_lit prim other (f2 "QUOTE" d) d``),
 ("pure_num", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other n.
    pure_lit prim other (VNum n) (VNum n)``),
 ("pure_str", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other x.
    pure_lit prim other (VStr x) (VStr x)``),
 ("list_pure_right", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other e x a d s r.
    pure_lit prim other a d ==> (ev_list prim other e (VCons x (VCons a VNil)) s r <=>
    (?v s1. ev prim other e x s (Ok v s1) /\ r = LOkL [v; d] s1) \/ (?result. ev prim other e x s result /\ abrupt result /\ r = LAb result))``),
 ("list_pure_left", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other e x a d s r.
    pure_lit prim other a d ==> (ev_list prim other e (VCons a (VCons x VNil)) s r <=>
    (?v s1. ev prim other e x s (Ok v s1) /\ r = LOkL [d; v] s1) \/ (?result. ev prim other e x s result /\ abrupt result /\ r = LAb result))``),
 ("apply_fn_prim", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) f vs s result.
    f <> TRUEP ==> (apply_fn prim f vs s result <=> prim f vs s result)``),
 ("sem_true", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other x.
    OptEquiv prim other x (f2 TRUEP x)``),
 ("sem_if_tf", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other c.
    OptEquiv prim other (f4 "IF" c (f2 "QUOTE" (VSym "true")) (f2 "QUOTE" (VSym "false"))) c``),
 ("sem_ifb", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other c a b a' b'.
    OptEquiv prim other a a' ==> OptEquiv prim other b b' ==> OptEquiv prim other (f4 "IF" c a b) (f4 "IF" c a' b')``),
 ("sem_let", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other k bs b b'.
    OptEquiv prim other b b' ==>
    OptEquiv prim other (f3 (if k then "LET*" else "LET") bs b) (f3 (if k then "LET*" else "LET") bs b')``),
 ("sem_progn", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other fs fs'.
    SeqEquiv prim other fs fs' ==> OptEquiv prim other (VCons (VSym "PROGN") fs) (VCons (VSym "PROGN") fs')``),
("sem_seq_one", ``!prim other l l'.
   OptEquiv prim other l l' ==> SeqEquiv prim other (VCons l VNil) (VCons l' VNil)``),
 ("sem_seq_cons", ``!prim other f b r b' r'.
   SeqEquiv prim other (VCons b r) (VCons b' r') ==>
   SeqEquiv prim other (VCons f (VCons b r)) (VCons f (VCons b' r'))``),
 ("sem_quote_true", ``!prim other.
   OptEquiv prim other (f2 "QUOTE" (VSym "true")) (VSym "T")``),
 ("sem_quote_false", ``!prim other.
   OptEquiv prim other (f2 "QUOTE" (VSym "false")) VNil``),
 ("sem_call", ``!prim other f g a1 a2.
   is_fn f = T ==> is_fn g = T ==> f <> TRUEP ==> g <> TRUEP ==>
   (!e s res. ev_list prim other e a1 s (LAb res) <=> ev_list prim other e a2 s (LAb res)) ==>
   (!e s t.
     (?vs s1 res. ev_list prim other e a1 s (LOkL vs s1) /\ prim f vs s1 res /\ shen_test res = t) <=>
     (?vs s1 res. ev_list prim other e a2 s (LOkL vs s1) /\ prim g vs s1 res /\ cl_test res = t)) ==>
   OptEquiv prim other (VCons (VSym f) a1) (VCons (VSym g) a2)``),
 ("sem_same_args", ``!prim other f g args.
   is_fn f = T ==> is_fn g = T ==> f <> TRUEP ==> g <> TRUEP ==>
   (!e s vs s1. ev_list prim other e args s (LOkL vs s1) ==> args_refine prim f vs g vs) ==>
   OptEquiv prim other (VCons (VSym f) args) (VCons (VSym g) args)``),
 ("sem_pred", ``!prim other f g args.
   is_fn f = T ==> is_fn g = T ==> f <> TRUEP ==> g <> TRUEP ==>
   pred_refines prim f g ==> OptEquiv prim other (VCons (VSym f) args) (VCons (VSym g) args)``),
 ("sem_pred1", ``!prim other f g x.
   is_fn f = T ==> is_fn g = T ==> f <> TRUEP ==> g <> TRUEP ==>
   (!v. args_refine prim f [v] g [v]) ==> OptEquiv prim other (f2 f x) (f2 g x)``),
("sem_pred2", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other f g x y.
    is_fn f = T ==> is_fn g = T ==> f <> TRUEP ==> g <> TRUEP ==>
    (!v w. args_refine prim f [v;w] g [v;w]) ==>
    OptEquiv prim other (f3 f x y) (f3 g x y)``),
 ("pred_refines_narrows", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) f g.
    pred_refines prim f g ==>
    (!v. args_refine prim f [v] g [v]) /\ (!v w. args_refine prim f [v;w] g [v;w])``),
 ("sem_args_map", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other f g a1 a2 m.
    is_fn f = T ==> is_fn g = T ==> f <> TRUEP ==> g <> TRUEP ==>
    (!e s $outcome. ev_list prim other e a1 s (LAb $outcome) <=> ev_list prim other e a2 s (LAb $outcome)) ==>
    (!e s vs s1. ev_list prim other e a1 s (LOkL vs s1) <=>
      ?ws. ev_list prim other e a2 s (LOkL ws s1) /\ vs = m ws) ==>
    (!e s ws s1. ev_list prim other e a2 s (LOkL ws s1) ==> args_refine prim f (m ws) g ws) ==>
    OptEquiv prim other (VCons (VSym f) a1) (VCons (VSym g) a2)``),
 ("shen_test_sbool", ``!($outcome:'a out). shen_test (sbool $outcome) = shen_test $outcome``),
 ("sht_true", ``!prim other e x (s:'a) s1.
    SHT prim other e x s (TT s1) <=> ev prim other e x s (Ok (VSym "true") s1)``),
 ("sht_false", ``!prim other e x (s:'a) s1.
    SHT prim other e x s (TF s1) <=> ev prim other e x s (Ok (VSym "false") s1)``),
 ("obs_sand", ``!prim other e x y (s:'a) t.
    SHT prim other e (f3 "and" x y) s t <=>
    (?s1. SHT prim other e x s (TT s1) /\ SHT prim other e y s1 t) \/
    (SHT prim other e x s t /\ not_tt t)``),
 ("obs_sor", ``!prim other e x y (s:'a) t.
    SHT prim other e (f3 "or" x y) s t <=>
    (?s1. SHT prim other e x s (TF s1) /\ SHT prim other e y s1 t) \/
    (SHT prim other e x s t /\ not_tf t)``),
("clt_tt", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other e x s s1. CLT prim other e x s (TT s1) <=>
   ?v. ev prim other e x s (Ok v s1) /\ v <> VNil``),
 ("clt_tf", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other e x s s1. CLT prim other e x s (TF s1) <=>
   ev prim other e x s (Ok VNil s1)``),
 ("obs_cand", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other e x y s t. CLT prim other e (f3 "AND" x y) s t <=>
   (?s1. CLT prim other e x s (TT s1) /\ CLT prim other e y s1 t) \/
   (CLT prim other e x s t /\ not_tt t)``),
 ("obs_cor", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other e x y s t. CLT prim other e (f3 "OR" x y) s t <=>
   (?s1. CLT prim other e x s (TF s1) /\ CLT prim other e y s1 t) \/
   (CLT prim other e x s t /\ not_tf t)``),
 ("sem_and", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other p q p' q'. OptEquiv prim other p p' ==> OptEquiv prim other q q' ==>
   OptEquiv prim other (f3 "and" p q) (f3 "AND" p' q')``),
 ("sem_or", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other p q p' q'. OptEquiv prim other p p' ==> OptEquiv prim other q q' ==>
   OptEquiv prim other (f3 "or" p q) (f3 "OR" p' q')``),
 ("obs_unary", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other test e f p s t (R:sv -> 'a -> 'a out).
   is_fn f = T ==> f <> TRUEP ==>
   (!v s res. prim f [v] s res <=> res = R v s) ==>
   (Obs prim other test e (f2 f p) s t <=>
     (?v s1. ev prim other e p s (Ok v s1) /\ test (R v s1) = t) \/
     (?res. ev prim other e p s res /\ abrupt res /\ test res = t))``),
 ("neg_obs", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other (obsRel:'a -> 'a tobs -> bool) (test:'a out -> 'a tobs)
                e p s t (R:sv -> 'a -> 'a out).
   (!s t. obsRel s t <=> Obs prim other test e p s t) ==>
   (!v s1. test (R v s1) = neg (test (Ok v s1))) ==>
   (!res. abrupt res ==> neg (test res) = test res) ==>
   (((?v s1. ev prim other e p s (Ok v s1) /\ test (R v s1) = t) \/
     (?res. ev prim other e p s res /\ abrupt res /\ test res = t)) <=>
    (?t0. obsRel s t0 /\ t = neg t0))``),
 ("sem_not", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other.
   (!v s res. prim "not" [v] s res <=> res = shen_not_result v s) ==>
   (!v s res. prim "NOT" [v] s res <=> res = cl_not_result v s) ==>
   !p p'. OptEquiv prim other p p' ==> OptEquiv prim other (f2 "not" p) (f2 "NOT" p')``),
 ("sem_null_right", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other. primitive_contracts prim ==>
   !x. OptEquiv prim other (f3 EQUALP x (f2 "QUOTE" VNil)) (f2 "NULL" x)``),
 ("sem_null_left", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other. primitive_contracts prim ==>
   !x. OptEquiv prim other (f3 EQUALP (f2 "QUOTE" VNil) x) (f2 "NULL" x)``),
 ("sem_swap_lit", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other f g x a d. is_fn f = T ==> is_fn g = T ==>
   f <> TRUEP ==> g <> TRUEP ==> pure_lit prim other a d ==>
   (!v. args_refine prim f [d;v] g [v;d]) ==>
   OptEquiv prim other (f3 f a x) (f3 g x a)``),
("sem_same2_lit_right", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other f g x a d.
   is_fn f = T ==> is_fn g = T ==> f <> TRUEP ==> g <> TRUEP ==>
   pure_lit prim other a d ==> (!v. args_refine prim f [v;d] g [v;d]) ==>
   OptEquiv prim other (f3 f x a) (f3 g x a)``),
 ("sem_same2_lit_left", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other f g x a d.
   is_fn f = T ==> is_fn g = T ==> f <> TRUEP ==> g <> TRUEP ==>
   pure_lit prim other a d ==> (!v. args_refine prim f [d;v] g [d;v]) ==>
   OptEquiv prim other (f3 f a x) (f3 g a x)``),
 ("fail_value", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other e s a s1.
   ev prim other e (VCons (VSym "fail") VNil) s (Ok a s1) ==>
   prim "fail" [] s (Ok a s1)``),
 ("sem_fail_left", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other.
   primitive_contracts prim ==> !x.
   OptEquiv prim other (f3 EQUALP (VCons (VSym "fail") VNil) x)
                       (f3 "EQ" (VCons (VSym "fail") VNil) x)``),
 ("sem_fail_right", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other.
   primitive_contracts prim ==> !x.
   OptEquiv prim other (f3 EQUALP x (VCons (VSym "fail") VNil))
                       (f3 "EQ" x (VCons (VSym "fail") VNil))``),
 ("qsafe_cons", ``!a b. qsafe (VCons a b) = T ==>
   qlocal (VCons a b) = T /\ qsafe a = T /\ qsafe b = T``),
 ("qlocal_right", ``!x d. qlocal (f3 EQUALP x (f2 "QUOTE" d)) = T ==> symbolic d = T``),
 ("qlocal_left", ``!x d. qlocal (f3 EQUALP (f2 "QUOTE" d) x) = T ==> symbolic d = T``),
("run_S", ``!n ce f vals.
   buriCLLowering$run (SUC n) expected_defs ce f vals =
   (case buriCLLowering$assoc f expected_defs of
      SOME cs => apply_clauses (callf n ce) cs vals
    | NONE => LUnsupported)``),
 ("match_pat_ext", ``!p v s s'. match_pat p v s = MOk s' ==>
   !x w. buriCLLowering$lookup x s = SOME w ==> buriCLLowering$lookup x s' = SOME w``),
 ("match_pat_bound", ``!p v s s'. match_pat p v s = MOk s' ==>
   !x. MEM x (pvars p) ==> ?w. buriCLLowering$lookup x s' = SOME w``),
 ("fill_ext", ``!p s s'.
   (!x. MEM x (pvars p) ==> ?w. buriCLLowering$lookup x s = SOME w) ==>
   (!x w. buriCLLowering$lookup x s = SOME w ==> buriCLLowering$lookup x s' = SOME w) ==>
   fill p s = fill p s'``),
 ("match_pat_fill", ``!p v s s'. match_pat p v s = MOk s' ==>
   no_wild p = T ==> v = fill p s'``),
 ("match_pats1", ``!p v s. match_pats [p] [v] [] = MOk s ==> match_pat p v [] = MOk s``),
 ("optimise_sound", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other.
   primitive_contracts prim ==> !ce n.
   (!v r. buriCLLowering$run n expected_defs ce OPT [v] = LOk r ==>
          qsafe v = T ==> OptEquiv prim other v r) /\
   (!v r. buriCLLowering$run n expected_defs ce SEQ [v] = LOk r ==>
          qsafe v = T ==> seq_ok prim other v r)``),
 ("emit_boolean_shape", ``!ce n p r.
   buriCLLowering$run n expected_defs ce EMIT_BOOL [p] = LOk r ==>
   r = f4 "IF" p (f2 "QUOTE" (VSym "true")) (f2 "QUOTE" (VSym "false"))``),
("emit_boolean_test", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other p.
   OptEquiv prim other (f4 "IF" p (f2 "QUOTE" (VSym "true")) (f2 "QUOTE" (VSym "false"))) p``),
 ("generated_if", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other c c' a b.
   OptEquiv prim other c c' ==> !e s outcome.
   ev prim other e (f4 "IF" c' a b) s outcome <=> shen_if prim other e c a b s outcome``),
 ("emit_if_refines", ``!(prim:string -> sv list -> 'a -> 'a out -> bool) other. primitive_contracts prim ==>
   !ce n t th el sc r. run n expected_defs ce EMIT_IF [t;th;el;sc] = LOk r ==>
   (t = VSym "true" /\ ce th sc = LOk r) \/
   (t = VSym "false" /\ ce el sc = LOk r) \/
   (?c a b. ce t sc = LOk c /\ ce th sc = LOk a /\ ce el sc = LOk b /\
      (qsafe c = T ==> !e s outcome. ev prim other e r s outcome <=> shen_if prim other e c a b s outcome))``),
 ("guard_rule_is_captured_guard", ``!v (s:'a).
   guard_result v s = guard_out v s
     (buriCLPortGuard$run buriCLPortCapture$captured_guard (guard_abs v))``),
 ("refine_by_fn", ``!f xs g ys.
   (case (model_fn f xs, model_fn g ys) of
      (SOME o1,SOME o2) => shen_test o1 = cl_test o2
    | (NONE,NONE) => T | _ => F) ==>
   args_refine model_prim f xs g ys``),
 ("res_test", ``!b. shen_test (res T b) = cl_test (res F b)``),
 ("sv_eqb_sym", ``!a b. sv_eqb a b = sv_eqb b a``),
 ("pred_model", ``!f g p.
   pred1 f = SOME (p,T) ==> pred1 g = SOME (p,F) ==>
   cmp_kind f = NONE ==> cmp_kind g = NONE ==> f <> EQUALP ==> g <> EQUALP ==>
   pred_refines model_prim f g``),
 ("cmp_model", ``!f g k.
   cmp_kind f = SOME (k,T) ==> cmp_kind g = SOME (k,F) ==>
   pred1 f = NONE ==> pred1 g = NONE ==>
   f <> EQUALP ==> g <> EQUALP ==>
   f <> "shen-cl.absequal" ==> g <> "shen-cl.absequal" ==>
   f <> "EQUAL" ==> g <> "EQUAL" ==>
   f <> "EQ" ==> g <> "EQ" ==>
   f <> "shen-cl.numeric-equal" ==> g <> "shen-cl.numeric-equal" ==>
   f <> "fail" ==> g <> "fail" ==>
   f <> "not" ==> g <> "not" ==>
   f <> "NOT" ==> g <> "NOT" ==>
   pred_refines model_prim f g``),
 ("model_contracts", ``primitive_contracts model_prim``),
 ("admitted_optimise_sound", ``!L (prim:string -> sv list -> 'a -> 'a out -> bool) other ce n v r.
   admitted_lowering L = T ==> primitive_contracts prim ==>
   run n (lowering_defs L) ce OPT [v] = LOk r ==> qsafe v = T ==> OptEquiv prim other v r``),
 ("admitted_emit_if_refines", ``!L (prim:string -> sv list -> 'a -> 'a out -> bool) other ce n t th el sc r.
   admitted_lowering L = T ==> primitive_contracts prim ==>
   run n (lowering_defs L) ce EMIT_IF [t;th;el;sc] = LOk r ==>
   (t = VSym "true" /\ ce th sc = LOk r) \/
   (t = VSym "false" /\ ce el sc = LOk r) \/
   (?c a b. ce t sc = LOk c /\ ce th sc = LOk a /\ ce el sc = LOk b /\
      (qsafe c = T ==> !e s outcome. ev prim other e r s outcome <=> shen_if prim other e c a b s outcome))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL CLLowering." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CLLowering." goals;
val _ = export_theory();
