(* Pure HOL4 Shen/0 subset tokenizer and parser (shen-jit v0.23).
   Handles whitespace, `\\` line comments, `(`, `)`, `{...}` type annotations
   (skipped with brace nesting), `#enum.field` constant tokens, decimal integers,
   and identifiers. Resolves `#enum.field` constants via an explicit constant table. *)
open HolKernel Parse boolLib bossLib;
open wordsTheory optionTheory listTheory stringTheory arithmeticTheory buriShen0CoreTheory;

val _ = new_theory "buriShen0Parse";

(* --- Token and S-expression types --- *)

Datatype:
  s0_tok =
    S0LParen
  | S0RParen
  | S0TokNum num
  | S0TokConst string
  | S0TokSym string
End

Datatype:
  s0_sexp =
    S0SNum num
  | S0SConst string
  | S0SSym string
  | S0SList (s0_sexp list)
End

Type s0_const_table = “:(string # word64) list”;

(* --- Character classification --- *)

Definition s0_is_space_def:
  s0_is_space (c:char) ⇔
    c = #" " ∨ c = #"\t" ∨ c = #"\n" ∨ c = #"\r"
End

Definition s0_is_digit_def:
  s0_is_digit (c:char) ⇔
    ORD #"0" ≤ ORD c ∧ ORD c ≤ ORD #"9"
End

Definition s0_is_delim_def:
  s0_is_delim (c:char) ⇔
    s0_is_space c ∨ c = #"(" ∨ c = #")" ∨ c = #"{" ∨ c = #"}"
End

Definition s0_digit_val_def:
  s0_digit_val (c:char) = ORD c - ORD #"0"
End

(* --- Scanning helpers --- *)

Definition s0_skip_comment_def:
  s0_skip_comment [] = [] ∧
  s0_skip_comment (c::cs) =
    if c = #"\n" then cs else s0_skip_comment cs
End

Definition s0_skip_brace_def:
  s0_skip_brace (depth:num) [] = NONE ∧
  s0_skip_brace depth (c::cs) =
    if c = #"{" then s0_skip_brace (SUC depth) cs
    else if c = #"}" then
      (if depth = 0 then SOME cs else s0_skip_brace (depth - 1) cs)
    else s0_skip_brace depth cs
End

Theorem s0_skip_brace_len:
  ∀depth cs rest. s0_skip_brace depth cs = SOME rest ⇒ LENGTH rest < LENGTH cs
Proof
  Induct_on ‘cs’ >> simp[s0_skip_brace_def] >> rpt strip_tac >>
  gvs[AllCaseEqs(), boolTheory.COND_EXPAND_IMP] >>
  res_tac >> decide_tac
QED

Definition s0_read_ident_def:
  s0_read_ident [] = ([], []) ∧
  s0_read_ident (c::cs) =
    if s0_is_delim c then ([], c::cs)
    else
      let (id, rest) = s0_read_ident cs in
        (c::id, rest)
End

Theorem s0_read_ident_len:
  ∀cs id rest. s0_read_ident cs = (id, rest) ⇒ LENGTH rest ≤ LENGTH cs
Proof
  Induct_on ‘cs’ >> simp[s0_read_ident_def] >> rpt strip_tac >>
  Cases_on ‘s0_is_delim h’ >> gvs[s0_read_ident_def] >>
  Cases_on ‘s0_read_ident cs’ >> gvs[] >>
  res_tac >> decide_tac
QED

Definition s0_read_digits_def:
  s0_read_digits [] = ([], []) ∧
  s0_read_digits (c::cs) =
    if s0_is_digit c then
      let (ds, rest) = s0_read_digits cs in
        (c::ds, rest)
    else ([], c::cs)
End

Theorem s0_read_digits_len:
  ∀cs ds rest. s0_read_digits cs = (ds, rest) ⇒ LENGTH rest ≤ LENGTH cs
Proof
  Induct_on ‘cs’ >> simp[s0_read_digits_def] >> rpt strip_tac >>
  Cases_on ‘s0_is_digit h’ >> gvs[s0_read_digits_def] >>
  Cases_on ‘s0_read_digits cs’ >> gvs[] >>
  res_tac >> decide_tac
QED

Definition s0_parse_nat_acc_def:
  s0_parse_nat_acc (acc:num) [] = acc ∧
  s0_parse_nat_acc acc (c::cs) =
    s0_parse_nat_acc (acc * 10 + s0_digit_val c) cs
End

Definition s0_all_digits_def:
  s0_all_digits [] = T ∧
  s0_all_digits (c::cs) = (s0_is_digit c ∧ s0_all_digits cs)
End

Theorem s0_skip_comment_len:
  ∀cs. LENGTH (s0_skip_comment cs) ≤ LENGTH cs
Proof
  Induct_on ‘cs’ >> simp[s0_skip_comment_def] >> rw[] >> decide_tac
QED

(* --- Tokenizer --- *)

Definition s0_tokenize_def:
  s0_tokenize [] = SOME [] ∧
  s0_tokenize (c::cs) =
    if s0_is_space c then
      s0_tokenize cs
    else if c = #"\\" then
      (case cs of
         c2::cs2 =>
           if c2 = #"\\" then s0_tokenize (s0_skip_comment cs2)
           else NONE
       | [] => NONE)
    else if c = #"{" then
      (case s0_skip_brace 0 cs of
         NONE => NONE
       | SOME rest => s0_tokenize rest)
    else if c = #"}" then
      NONE
    else if c = #"(" then
      OPTION_MAP (CONS S0LParen) (s0_tokenize cs)
    else if c = #")" then
      OPTION_MAP (CONS S0RParen) (s0_tokenize cs)
    else if c = #"#" then
      (let (name, rest) = s0_read_ident cs in
         if name = "" then NONE
         else OPTION_MAP (CONS (S0TokConst name)) (s0_tokenize rest))
    else
      (let (tok, rest) = s0_read_ident (c::cs) in
         if tok ≠ "" ∧ s0_all_digits tok then
           OPTION_MAP (CONS (S0TokNum (s0_parse_nat_acc 0 tok))) (s0_tokenize rest)
         else
           OPTION_MAP (CONS (S0TokSym tok)) (s0_tokenize rest))
Termination
  WF_REL_TAC ‘measure LENGTH’ >> rpt strip_tac >>
  gvs[s0_read_ident_def, s0_is_delim_def] >>
  TRY (drule s0_skip_brace_len >> decide_tac) >>
  TRY (qspecl_then [‘cs2’] assume_tac s0_skip_comment_len >> decide_tac) >>
  TRY (drule s0_read_ident_len >> decide_tac) >>
  TRY (Cases_on ‘s0_read_ident cs’ >> gvs[] >> drule s0_read_ident_len >> decide_tac)
End

(* --- S-expression parser --- *)

Definition s0_parse_sexp_def:
  s0_parse_sexp 0 _ = NONE ∧
  s0_parse_sexp (SUC f) [] = NONE ∧
  s0_parse_sexp (SUC f) (t::ts) =
    (case t of
       S0LParen =>
         (case s0_parse_sexp_list f ts of
            NONE => NONE
          | SOME (xs, rest) => SOME (S0SList xs, rest))
     | S0RParen => NONE
     | S0TokNum n => SOME (S0SNum n, ts)
     | S0TokConst s => SOME (S0SConst s, ts)
     | S0TokSym s => SOME (S0SSym s, ts)) ∧
  s0_parse_sexp_list 0 _ = NONE ∧
  s0_parse_sexp_list (SUC f) [] = NONE ∧
  s0_parse_sexp_list (SUC f) (t::ts) =
    (if t = S0RParen then SOME ([], ts)
     else
       case s0_parse_sexp f (t::ts) of
         NONE => NONE
       | SOME (x, rest) =>
           (case s0_parse_sexp_list f rest of
              NONE => NONE
            | SOME (xs, rest2) => SOME (x::xs, rest2)))
Termination
  WF_REL_TAC ‘measure (λx. case x of INL (f, _) => f | INR (f, _) => f)’ >>
  simp[]
End

Definition s0_parse_sexps_def:
  s0_parse_sexps 0 [] = SOME [] ∧
  s0_parse_sexps 0 (_::_) = NONE ∧
  s0_parse_sexps (SUC f) [] = SOME [] ∧
  s0_parse_sexps (SUC f) toks =
    (case s0_parse_sexp (SUC f) toks of
       NONE => NONE
     | SOME (x, rest) =>
         OPTION_MAP (CONS x) (s0_parse_sexps f rest))
End

Definition s0_parse_sexps_all_def:
  s0_parse_sexps_all toks = s0_parse_sexps (SUC (LENGTH toks)) toks
End

(* --- Constant table lookup --- *)

Definition s0_resolve_const_def:
  s0_resolve_const ([]:s0_const_table) _ = NONE ∧
  s0_resolve_const ((k, v)::rest) name =
    if k = name then SOME v else s0_resolve_const rest name
End

(* --- AST lowering from S-expressions --- *)

Definition s0_parse_key_def:
  s0_parse_key (tbl:s0_const_table) (S0SNum n) = SOME (n2w n : word64) ∧
  s0_parse_key tbl (S0SConst s) = s0_resolve_const tbl s ∧
  s0_parse_key tbl _ = NONE
End

Definition s0_parse_keys_def:
  s0_parse_keys tbl [] = SOME [] ∧
  s0_parse_keys tbl (x::xs) =
    (case (s0_parse_key tbl x, s0_parse_keys tbl xs) of
       (SOME k, SOME ks) => SOME (k::ks)
     | _ => NONE)
End

Definition s0_parse_one_of_def:
  s0_parse_one_of tbl (v:string) (S0SList (S0SSym kw :: S0SSym v2 :: ks)) =
    (if kw = "one-of" ∧ v = v2 ∧ ks ≠ [] then s0_parse_keys tbl ks else NONE) ∧
  s0_parse_one_of tbl v _ = NONE
End

Definition s0_parse_params_def:
  s0_parse_params [] = SOME [] ∧
  s0_parse_params (S0SSym p :: rest) =
    OPTION_MAP (CONS p) (s0_parse_params rest) ∧
  s0_parse_params _ = NONE
End

Definition s0_build_or_def:
  s0_build_or [] = NONE ∧
  s0_build_or [e] = SOME e ∧
  s0_build_or (e::es) =
    OPTION_MAP (S0Or e) (s0_build_or es)
End

Definition s0_parse_expr_def:
  s0_parse_expr (tbl:s0_const_table) (S0SNum n) = SOME (S0LitW (n2w n)) ∧
  s0_parse_expr tbl (S0SConst s) = OPTION_MAP S0LitW (s0_resolve_const tbl s) ∧
  s0_parse_expr tbl (S0SSym s) =
    (if s = "true" then SOME (S0LitB T)
     else if s = "false" then SOME (S0LitB F)
     else SOME (S0Var s)) ∧
  s0_parse_expr tbl (S0SList []) = NONE ∧
  s0_parse_expr tbl (S0SList (S0SSym head :: args)) =
    (if head = "bit-and" then
       (case args of
          [e1; e2] =>
            (case (s0_parse_expr tbl e1, s0_parse_expr tbl e2) of
               (SOME a, SOME b) => SOME (S0BitAnd a b)
             | _ => NONE)
        | _ => NONE)
     else if head = "bit-or" then
       (case args of
          [e1; e2] =>
            (case (s0_parse_expr tbl e1, s0_parse_expr tbl e2) of
               (SOME a, SOME b) => SOME (S0BitOr a b)
             | _ => NONE)
        | _ => NONE)
     else if head = "shl" then
       (case args of
          [e; S0SNum n] => OPTION_MAP (λa. S0Shl a n) (s0_parse_expr tbl e)
        | _ => NONE)
     else if head = "shr" then
       (case args of
          [e; S0SNum n] => OPTION_MAP (λa. S0Shr a n) (s0_parse_expr tbl e)
        | _ => NONE)
     else if head = "i64.shr" then
       (case args of
          [e; S0SNum n] => OPTION_MAP (λa. S0Ashr a n) (s0_parse_expr tbl e)
        | _ => NONE)
     else if head = "wrap+" then
       (case args of
          [e1; e2] =>
            (case (s0_parse_expr tbl e1, s0_parse_expr tbl e2) of
               (SOME a, SOME b) => SOME (S0WrapAdd a b)
             | _ => NONE)
        | _ => NONE)
     else if head = "=" then
       (case args of
          [e1; e2] =>
            (case (s0_parse_expr tbl e1, s0_parse_expr tbl e2) of
               (SOME a, SOME b) => SOME (S0Eq a b)
             | _ => NONE)
        | _ => NONE)
     else if head = "or" then
       (case s0_parse_expr_list tbl args of
          SOME es => s0_build_or es
        | NONE => NONE)
     else if head = "if" then
       (case args of
          [c; t; e] =>
            (case (s0_parse_expr tbl c, s0_parse_expr tbl t, s0_parse_expr tbl e) of
               (SOME a, SOME b, SOME d) => SOME (S0If a b d)
             | _ => NONE)
        | _ => NONE)
     else if head = "let" then
       s0_parse_let tbl args
     else if head = "usize.bits-i64" ∨ head = "i64.bits-usize" then
       (case args of
          [e] => s0_parse_expr tbl e
        | _ => NONE)
     else if head = "jump-table" then
       (case args of
          scrut :: rest =>
            (case (s0_parse_expr tbl scrut, s0_parse_jt_arms tbl rest) of
               (SOME s, SOME (arms, dflt)) => SOME (S0JumpTable s arms dflt)
             | _ => NONE)
        | [] => NONE)
     else
       OPTION_MAP (S0Call head) (s0_parse_expr_list tbl args)) ∧
  s0_parse_expr tbl (S0SList (_ :: _)) = NONE ∧
  s0_parse_expr_list tbl [] = SOME [] ∧
  s0_parse_expr_list tbl (e::es) =
    (case (s0_parse_expr tbl e, s0_parse_expr_list tbl es) of
       (SOME a, SOME es') => SOME (a::es')
     | _ => NONE) ∧
  s0_parse_let tbl xs =
    (case xs of
       [body] => s0_parse_expr tbl body
     | (S0SSym x :: e :: rest) =>
         (case (s0_parse_expr tbl e, s0_parse_let tbl rest) of
            (SOME a, SOME b) => SOME (S0Let x a b)
          | _ => NONE)
     | _ => NONE) ∧
  s0_parse_jt_arms tbl xs =
    (case xs of
       [k; S0SSym arr; dflt] =>
         if k = S0SSym "_" ∧ arr = "->" then
           OPTION_MAP (λd. ([], d)) (s0_parse_expr tbl dflt)
         else NONE
     | (k :: S0SSym arr :: body :: rest) =>
         if arr ≠ "->" then NONE
         else
           (case rest of
              (S0SSym wh :: guard :: rest2) =>
                if wh = "where" then
                  (case k of
                     S0SSym v =>
                       (case (s0_parse_one_of tbl v guard,
                              s0_parse_expr tbl body,
                              s0_parse_jt_arms tbl rest2) of
                          (SOME ks, SOME b, SOME (arms, dflt)) =>
                            SOME ((ks, b)::arms, dflt)
                        | _ => NONE)
                   | _ => NONE)
                else
                  (case (s0_parse_key tbl k,
                         s0_parse_expr tbl body,
                         s0_parse_jt_arms tbl rest) of
                     (SOME kv, SOME b, SOME (arms, dflt)) =>
                       SOME (([kv], b)::arms, dflt)
                   | _ => NONE)
            | _ =>
                (case (s0_parse_key tbl k,
                       s0_parse_expr tbl body,
                       s0_parse_jt_arms tbl rest) of
                   (SOME kv, SOME b, SOME (arms, dflt)) =>
                     SOME (([kv], b)::arms, dflt)
                 | _ => NONE))
     | _ => NONE)
Termination
  WF_REL_TAC ‘measure (λx. case x of
    INL (_, e) => s0_sexp_size e
  | INR (INL (_, es)) => s0_sexp1_size es
  | INR (INR (INL (_, es))) => s0_sexp1_size es
  | INR (INR (INR (_, es))) => s0_sexp1_size es)’ >>
  simp[fetch "-" "s0_sexp_size_def"]
End

Definition s0_split_define_def:
  s0_split_define acc xs =
    (case xs of
       [S0SSym arr; body] =>
         if arr = "->" then SOME (REVERSE acc, body) else NONE
     | (S0SSym p :: rest) => s0_split_define (p::acc) rest
     | _ => NONE)
End

Definition s0_parse_def_def:
  s0_parse_def (tbl:s0_const_table) (S0SList (S0SSym "define" :: S0SSym name :: rest)) =
    (case s0_split_define [] rest of
       SOME (params, body_sexp) =>
         OPTION_MAP (λbody. (name, params, body)) (s0_parse_expr tbl body_sexp)
     | NONE => NONE) ∧
  s0_parse_def tbl _ = NONE
End

Definition s0_parse_defs_def:
  s0_parse_defs tbl [] = SOME [] ∧
  s0_parse_defs tbl (x::xs) =
    (case (s0_parse_def tbl x, s0_parse_defs tbl xs) of
       (SOME d, SOME ds) => SOME (d::ds)
     | _ => NONE)
End

Definition s0_parse_prog_def:
  s0_parse_prog (tbl:s0_const_table) (src:string) =
    (case s0_tokenize src of
       NONE => NONE
     | SOME toks =>
         (case s0_parse_sexps_all toks of
            NONE => NONE
          | SOME sexps => s0_parse_defs tbl sexps))
End

(* --- Basic sanity lemmas on the parser --- *)

Theorem s0_parse_prog_empty:
  ∀tbl. s0_parse_prog tbl "" = SOME []
Proof
  simp[s0_parse_prog_def, s0_tokenize_def, s0_parse_sexps_all_def,
       s0_parse_sexps_def, s0_parse_defs_def]
QED

Theorem s0_parse_sexps_all_empty:
  s0_parse_sexps_all [] = SOME []
Proof
  simp[s0_parse_sexps_all_def, s0_parse_sexps_def]
QED

Theorem s0_tokenize_skip_comment_nl:
  ∀cs. s0_tokenize ("\\\\" ++ cs) = s0_tokenize (s0_skip_comment cs)
Proof
  simp[s0_tokenize_def, s0_is_space_def]
QED

Theorem s0_resolve_const_found:
  ∀k v rest. s0_resolve_const ((k, v)::rest) k = SOME v
Proof
  simp[s0_resolve_const_def]
QED

val _ = export_theory ();
