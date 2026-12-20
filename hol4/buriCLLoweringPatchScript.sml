open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriCLWrappersTheory buriCLLoweringTheory;
val _ = new_theory "buriCLLoweringPatch";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["body", "params", "other", "sym", "call", "cond", "bs"];
Definition sym_guard_def:
 sym_guard = buriCLLowering$P [buriCLLowering$A "and"; buriCLLowering$P [buriCLLowering$A "="; buriCLLowering$cl_ "quote"; buriCLLowering$A "Quote"]; buriCLLowering$P [buriCLLowering$A "symbol?"; buriCLLowering$A "S"]]
End

Definition expected_optimise_p_def:
 expected_optimise_p = buriCLLowering$P ([buriCLLowering$A "define"; buriCLLowering$A "optimise-boolean-check";
 buriCLLowering$B [buriCLLowering$A "If"; buriCLLowering$A "Test"; buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$A "true"]; buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$A "false"]]; buriCLLowering$A "->"; buriCLLowering$A "Test";
   buriCLLowering$A "where"; buriCLLowering$P [buriCLLowering$A "and"; buriCLLowering$is_ "If" "if"; buriCLLowering$is_ "Quote" "quote"];
 buriCLLowering$B [buriCLLowering$A "Let"; buriCLLowering$A "Bindings"; buriCLLowering$A "Body"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$A "Let"; buriCLLowering$A "Bindings"; buriCLLowering$opt_ "Body"];
   buriCLLowering$A "where"; buriCLLowering$P [buriCLLowering$A "or"; buriCLLowering$is_ "Let" "let"; buriCLLowering$is_ "Let" "let*"];
 buriCLLowering$B [buriCLLowering$A "Progn"; buriCLLowering$SBar; buriCLLowering$A "Forms"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$A "Progn"; buriCLLowering$SBar; buriCLLowering$P [buriCLLowering$A "optimise-boolean-sequence"; buriCLLowering$A "Forms"]];
   buriCLLowering$A "where"; buriCLLowering$is_ "Progn" "progn";
 buriCLLowering$B [buriCLLowering$A "If"; buriCLLowering$A "Test"; buriCLLowering$A "Then"; buriCLLowering$A "Else"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$A "If"; buriCLLowering$A "Test"; buriCLLowering$opt_ "Then"; buriCLLowering$opt_ "Else"];
   buriCLLowering$A "where"; buriCLLowering$is_ "If" "if";
 buriCLLowering$B [buriCLLowering$A "cons?"; buriCLLowering$A "X"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "consp"; buriCLLowering$A "X"];
 buriCLLowering$B [buriCLLowering$A "string?"; buriCLLowering$A "X"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "stringp"; buriCLLowering$A "X"];
 buriCLLowering$B [buriCLLowering$A "number?"; buriCLLowering$A "X"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "numberp"; buriCLLowering$A "X"];
 buriCLLowering$B [buriCLLowering$A "empty?"; buriCLLowering$A "X"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "null"; buriCLLowering$A "X"];
 buriCLLowering$B [buriCLLowering$A "and"; buriCLLowering$A "P"; buriCLLowering$A "Q"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "and"; buriCLLowering$opt_ "P"; buriCLLowering$opt_ "Q"];
 buriCLLowering$B [buriCLLowering$A "or"; buriCLLowering$A "P"; buriCLLowering$A "Q"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "or"; buriCLLowering$opt_ "P"; buriCLLowering$opt_ "Q"];
 buriCLLowering$B [buriCLLowering$A "not"; buriCLLowering$A "P"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "not"; buriCLLowering$opt_ "P"];
 buriCLLowering$equal2 (buriCLLowering$A "X") (buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$B []]); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "null"; buriCLLowering$A "X"]; buriCLLowering$A "where"; buriCLLowering$is_ "Quote" "quote";
 buriCLLowering$equal2 (buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$B []]) (buriCLLowering$A "X"); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "null"; buriCLLowering$A "X"]; buriCLLowering$A "where"; buriCLLowering$is_ "Quote" "quote";
 buriCLLowering$equal2 (buriCLLowering$B [buriCLLowering$A "fail"]) (buriCLLowering$A "X"); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "eq"; buriCLLowering$B [buriCLLowering$A "fail"]; buriCLLowering$A "X"];
 buriCLLowering$equal2 (buriCLLowering$A "X") (buriCLLowering$B [buriCLLowering$A "fail"]); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "eq"; buriCLLowering$A "X"; buriCLLowering$B [buriCLLowering$A "fail"]];
 buriCLLowering$equal2 (buriCLLowering$A "S") (buriCLLowering$A "X"); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "equal"; buriCLLowering$A "S"; buriCLLowering$A "X"]; buriCLLowering$A "where"; buriCLLowering$P [buriCLLowering$A "string?"; buriCLLowering$A "S"];
 buriCLLowering$equal2 (buriCLLowering$A "X") (buriCLLowering$A "S"); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "equal"; buriCLLowering$A "X"; buriCLLowering$A "S"]; buriCLLowering$A "where"; buriCLLowering$P [buriCLLowering$A "string?"; buriCLLowering$A "S"];
 buriCLLowering$equal2 (buriCLLowering$A "X") (buriCLLowering$A "N"); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$kl_ "numeric-equal"; buriCLLowering$A "X"; buriCLLowering$A "N"]; buriCLLowering$A "where"; buriCLLowering$P [buriCLLowering$A "number?"; buriCLLowering$A "N"];
 buriCLLowering$equal2 (buriCLLowering$A "N") (buriCLLowering$A "X"); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$kl_ "numeric-equal"; buriCLLowering$A "X"; buriCLLowering$A "N"]; buriCLLowering$A "where"; buriCLLowering$P [buriCLLowering$A "number?"; buriCLLowering$A "N"];
 buriCLLowering$equal2 (buriCLLowering$A "X") (buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$A "S"]); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "eq"; buriCLLowering$A "X"; buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$A "S"]];
   buriCLLowering$A "where"; sym_guard;
 buriCLLowering$equal2 (buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$A "S"]) (buriCLLowering$A "X"); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "eq"; buriCLLowering$A "X"; buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$A "S"]];
   buriCLLowering$A "where"; sym_guard;
 buriCLLowering$equal2 (buriCLLowering$A "X") (buriCLLowering$A "Y"); buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$kl_ "absequal"; buriCLLowering$A "X"; buriCLLowering$A "Y"];
 buriCLLowering$B [buriCLLowering$A "greater?"; buriCLLowering$A "X"; buriCLLowering$A "Y"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ ">"; buriCLLowering$A "X"; buriCLLowering$A "Y"];
 buriCLLowering$B [buriCLLowering$A "greater-than-or-equal-to?"; buriCLLowering$A "X"; buriCLLowering$A "Y"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ ">="; buriCLLowering$A "X"; buriCLLowering$A "Y"];
 buriCLLowering$B [buriCLLowering$A "less?"; buriCLLowering$A "X"; buriCLLowering$A "Y"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "<"; buriCLLowering$A "X"; buriCLLowering$A "Y"];
 buriCLLowering$B [buriCLLowering$A "less-than-or-equal-to?"; buriCLLowering$A "X"; buriCLLowering$A "Y"]; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "<="; buriCLLowering$A "X"; buriCLLowering$A "Y"];
 buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$A "true"]; buriCLLowering$A "->"; buriCLLowering$cl_ "t"; buriCLLowering$A "where"; buriCLLowering$is_ "Quote" "quote";
 buriCLLowering$B [buriCLLowering$A "Quote"; buriCLLowering$A "false"]; buriCLLowering$A "->"; buriCLLowering$cl_ "nil"; buriCLLowering$A "where"; buriCLLowering$is_ "Quote" "quote";
 buriCLLowering$A "Exp"; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$A "true?"; buriCLLowering$A "Exp"]])
End

Definition expected_emit_cond_def:
 expected_emit_cond = buriCLLowering$P [buriCLLowering$A "define"; buriCLLowering$A "emit-cond";
 buriCLLowering$A "Clauses"; buriCLLowering$A "Scope"; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$cl_ "cond"; buriCLLowering$SBar; buriCLLowering$P [buriCLLowering$A "emit-cond-clauses"; buriCLLowering$A "Clauses"; buriCLLowering$A "Scope"]]]
End

Definition cond_general_def:
 cond_general = [
 buriCLLowering$B [buriCLLowering$B [buriCLLowering$A "false"; buriCLLowering$A "_"]; buriCLLowering$SBar; buriCLLowering$A "Rest"]; buriCLLowering$A "Scope"; buriCLLowering$A "->"; buriCLLowering$P [buriCLLowering$A "emit-cond-clauses"; buriCLLowering$A "Rest"; buriCLLowering$A "Scope"];
 buriCLLowering$B [buriCLLowering$B [buriCLLowering$A "true"; buriCLLowering$A "Body"]; buriCLLowering$SBar; buriCLLowering$A "_"]; buriCLLowering$A "Scope"; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$B [buriCLLowering$cl_ "t"; buriCLLowering$ce_ "Body"]];
 buriCLLowering$B [buriCLLowering$B [buriCLLowering$A "Test"; buriCLLowering$A "Body"]; buriCLLowering$SBar; buriCLLowering$A "Rest"]; buriCLLowering$A "Scope";
 buriCLLowering$A "->"; buriCLLowering$P [buriCLLowering$A "let"; buriCLLowering$A "CompiledTest"; buriCLLowering$P [buriCLLowering$A "optimise-boolean-check"; buriCLLowering$ce_ "Test"];
            buriCLLowering$A "CompiledBody"; buriCLLowering$ce_ "Body";
            buriCLLowering$A "CompiledRest"; buriCLLowering$P [buriCLLowering$A "emit-cond-clauses"; buriCLLowering$A "Rest"; buriCLLowering$A "Scope"];
            buriCLLowering$B [buriCLLowering$B [buriCLLowering$A "CompiledTest"; buriCLLowering$A "CompiledBody"]; buriCLLowering$SBar; buriCLLowering$A "CompiledRest"]]]
End

Definition expected_emit_cond_clauses_p_def:
 expected_emit_cond_clauses_p = buriCLLowering$P ([buriCLLowering$A "define"; buriCLLowering$A "emit-cond-clauses";
 buriCLLowering$B []; buriCLLowering$A "Scope"; buriCLLowering$A "->"; buriCLLowering$B [buriCLLowering$B [buriCLLowering$cl_ "t"; buriCLLowering$P [buriCLLowering$A "compile-expression"; buriCLLowering$B [buriCLLowering$A "simple-error"; buriCLLowering$SStr "condition failure"]; buriCLLowering$A "Scope"]]]]
 ++ cond_general)
End

Definition expected_emit_cond_clauses_stock_def:
 expected_emit_cond_clauses_stock = buriCLLowering$P ([buriCLLowering$A "define"; buriCLLowering$A "emit-cond-clauses";
 buriCLLowering$B []; buriCLLowering$A "_"; buriCLLowering$A "->"; buriCLLowering$B []] ++ cond_general)
End

Definition reviewed_sysfuncs_p_def:
 reviewed_sysfuncs_p =
 ["define"; "true"; "false"; "->"; "where"; "and"; "="; "if"; "or"; "let";
  "cons?"; "string?"; "number?"; "empty?"; "null"; "not"; "fail"; "symbol?";
  ">"; ">="; "<"; "<="; "cond"; "simple-error"; "_"]
End

Datatype:
 patch_source = mk_patch_source buriCLLowering$src buriCLLowering$src buriCLLowering$src buriCLLowering$src buriCLLowering$src buriCLLowering$src (string list)
End
Definition ps_package_def:
 ps_package (mk_patch_source a b c d e f g) = a
End
Definition ps_optimise_def:
 ps_optimise (mk_patch_source a b c d e f g) = b
End
Definition ps_sequence_def:
 ps_sequence (mk_patch_source a b c d e f g) = c
End
Definition ps_emit_cond_def:
 ps_emit_cond (mk_patch_source a b c d e f g) = d
End
Definition ps_emit_cond_clauses_def:
 ps_emit_cond_clauses (mk_patch_source a b c d e f g) = e
End
Definition ps_stock_cond_def:
 ps_stock_cond (mk_patch_source a b c d e f g) = f
End
Definition ps_sysfuncs_def:
 ps_sysfuncs (mk_patch_source a b c d e f g) = g
End
Definition admitted_patch_def:
 admitted_patch L =
   (buriCLLowering$src_eqb (ps_package L) buriCLLowering$expected_package /\
    buriCLLowering$src_eqb (ps_optimise L) expected_optimise_p /\
    buriCLLowering$src_eqb (ps_sequence L) buriCLLowering$expected_sequence /\
    buriCLLowering$src_eqb (ps_emit_cond L) expected_emit_cond /\
    buriCLLowering$src_eqb (ps_emit_cond_clauses L) expected_emit_cond_clauses_p /\
    buriCLLowering$src_eqb (ps_stock_cond L) expected_emit_cond_clauses_stock /\
    buriCLLowering$set_eqb (ps_sysfuncs L) reviewed_sysfuncs_p)
End
Definition internal_p_def:
 internal_p (p:string) (ext:string list) (s:string) =
   (~buriCLLowering$mem s ext /\ ~buriCLLowering$sng s /\ ~buriCLLowering$dbl s /\
    ~(buriCLLowering$mem s reviewed_sysfuncs_p \/ TAKE (LENGTH "lisp.") s = "lisp.") /\
    ~buriCLLowering$is_variable s /\ ~(TAKE (LENGTH "shen.") s = "shen.") /\
    ~(TAKE (LENGTH (p ++ ".")) s = p ++ "."))
End

Definition resolve_p_def:
 resolve_p p ext s = if internal_p p ext s then p ++ "." ++ s else s
End
Definition ECOND_def:
 ECOND = "shen-cl.emit-cond"
End

Definition ECC_def:
 ECC = "shen-cl.emit-cond-clauses"
End

Definition compile_patch_def:
 compile_patch L =
   case buriCLLowering$package_of (ps_package L) of
     SOME (p,ext) =>
       (let r = resolve_p p ext in
        case (buriCLLowering$define_of r (ps_optimise L), buriCLLowering$define_of r (ps_sequence L),
              buriCLLowering$define_of r (ps_emit_cond L), buriCLLowering$define_of r (ps_emit_cond_clauses L),
              buriCLLowering$define_of r (ps_stock_cond L)) of
          (SOME d1,SOME d2,SOME d3,SOME d4,SOME d5) =>
            if FST d1 = buriCLLowering$OPT /\ FST d2 = buriCLLowering$SEQ /\ FST d3 = ECOND /\
               FST d4 = ECC /\ FST d5 = ECC
            then SOME ([d1;d2;d3;d4],[d5]) else NONE
        | _ => NONE)
   | NONE => NONE
End
Definition expected_patch_def:
 expected_patch = mk_patch_source buriCLLowering$expected_package expected_optimise_p buriCLLowering$expected_sequence
 expected_emit_cond expected_emit_cond_clauses_p expected_emit_cond_clauses_stock reviewed_sysfuncs_p
End

Definition expected_pair_def:
 expected_pair = case compile_patch expected_patch of SOME d => d | NONE => ([],[])
End
Definition patched_defs_def:
 patched_defs = FST expected_pair
End
Definition stock_cond_defs_def:
 stock_cond_defs = SND expected_pair
End
Definition patch_defs_def:
 patch_defs L = case compile_patch L of SOME d => d | NONE => ([],[])
End

Definition builtin_p_def:
 builtin_p sym call f vals =
   if f = "symbol?" then
     (case vals of [v] => buriCLLowering$LOk (buriCLLowering$shen_bool (sym v)) | _ => buriCLLowering$LUnsupported)
   else buriCLLowering$apply_builtin call f vals
End
Definition eval_p_def:
 (eval_p sym call s (buriCLLowering$EVar x) =
    case buriCLLowering$lookup x s of SOME v => buriCLLowering$LOk v | NONE => buriCLLowering$LUnsupported) /\
 (eval_p sym call s (buriCLLowering$EConst v) = buriCLLowering$LOk v) /\
 (eval_p sym call s (buriCLLowering$ECons a b) =
    case eval_p sym call s a of
      buriCLLowering$LOk x => (case eval_p sym call s b of buriCLLowering$LOk y => buriCLLowering$LOk (buriCLLowering$VCons x y) | r => r)
    | r => r) /\
 (eval_p sym call s (buriCLLowering$EApp f args) =
    if f = "let" then
      (case eval_p_args sym call T s args of INR result => result | INL _ => buriCLLowering$LUnsupported)
    else if f = "and" \/ f = "or" then
      (case args of
         [a;b] =>
           (case eval_p sym call s a of
              buriCLLowering$LOk x =>
                if buriCLLowering$is_true x then
                  (if f = "or" then buriCLLowering$LOk x else
                     case eval_p sym call s b of
                       buriCLLowering$LOk y => if buriCLLowering$is_true y \/ buriCLLowering$is_false y then buriCLLowering$LOk y else buriCLLowering$LUnsupported
                     | r => r)
                else if buriCLLowering$is_false x then
                  (if f = "and" then buriCLLowering$LOk x else
                     case eval_p sym call s b of
                       buriCLLowering$LOk y => if buriCLLowering$is_true y \/ buriCLLowering$is_false y then buriCLLowering$LOk y else buriCLLowering$LUnsupported
                     | r => r)
                else buriCLLowering$LUnsupported
            | r => r)
       | _ => buriCLLowering$LUnsupported)
    else case eval_p_args sym call F s args of
           INL vals => builtin_p sym call f vals
         | INR x => x) /\
 (* In let mode INR carries the final body result or the first failure. *)
 (eval_p_args sym call T s [] = INR buriCLLowering$LUnsupported) /\
 (eval_p_args sym call T s [b] = INR (eval_p sym call s b)) /\
 (eval_p_args sym call T s (x::a::rest) =
    case x of
      buriCLLowering$EVar name => (case eval_p sym call s a of
          buriCLLowering$LOk v => eval_p_args sym call T ((name,v)::s) rest
        | result => INR result)
    | _ => INR buriCLLowering$LUnsupported) /\
 (eval_p_args sym call F s [] = INL []) /\
 (eval_p_args sym call F s (a::r) =
    case eval_p sym call s a of
      buriCLLowering$LOk v => (case eval_p_args sym call F s r of INL vs => INL (v::vs) | INR x => INR x)
    | x => INR x)
Termination
 WF_REL_TAC `measure (λz. case z of INL (sym,call,s,e) => buriCLLowering$expr_size e
                                  | INR (sym,call,mode,s,es) => buriCLLowering$expr1_size es)` >>
 simp [DB.fetch "buriCLLowering" "expr_size_def"]
End
Definition apply_clauses_p_def:
 (apply_clauses_p sym call [] vals = buriCLLowering$LNoMatch) /\
 (apply_clauses_p sym call (c::rest) vals =
    case buriCLLowering$match_pats (buriCLLowering$c_pats c) vals [] of
      buriCLLowering$MNo => apply_clauses_p sym call rest vals
    | buriCLLowering$MUnsup => buriCLLowering$LUnsupported
    | buriCLLowering$MOk s =>
        (case buriCLLowering$c_guard c of
           NONE => eval_p sym call s (buriCLLowering$c_rhs c)
         | SOME g =>
             (case eval_p sym call s g of
                buriCLLowering$LOk v => if buriCLLowering$is_true v then eval_p sym call s (buriCLLowering$c_rhs c)
                         else if buriCLLowering$is_false v then apply_clauses_p sym call rest vals else buriCLLowering$LUnsupported
              | x => x)))
End
Definition guard_holds_p_def:
 guard_holds_p sym call s g =
   case g of NONE => T | SOME e => (?v. eval_p sym call s e = buriCLLowering$LOk v /\ buriCLLowering$is_true v = T)
End
Definition run_p_def:
 (run_p sym 0 D ce f vals = buriCLLowering$LFuel) /\
 (run_p sym (SUC n) D ce f vals =
    case buriCLLowering$assoc f D of
      SOME cs => apply_clauses_p sym
        (λg vs. if g = buriCLLowering$CE then (case vs of [a;b] => ce a b | _ => buriCLLowering$LUnsupported)
                else run_p sym n D ce g vs) cs vals
    | NONE => buriCLLowering$LUnsupported)
Termination
 WF_REL_TAC `measure (λ(sym,n,D,ce,f,vals). n)` >> simp []
End
Definition callf_p_def:
 callf_p sym n ce g vs =
   if g = buriCLLowering$CE then (case vs of [a;b] => ce a b | _ => buriCLLowering$LUnsupported)
   else run_p sym n patched_defs ce g vs
End
Definition opt_clauses_p_def:
 opt_clauses_p = case buriCLLowering$assoc buriCLLowering$OPT patched_defs of SOME cs => cs | NONE => []
End
Definition seq_clauses_p_def:
 seq_clauses_p = case buriCLLowering$assoc buriCLLowering$SEQ patched_defs of SOME cs => cs | NONE => []
End
Definition ecc_clauses_p_def:
 ecc_clauses_p = case buriCLLowering$assoc ECC patched_defs of SOME cs => cs | NONE => []
End
Definition ecc_clauses_stock_def:
 ecc_clauses_stock = case buriCLLowering$assoc ECC stock_cond_defs of SOME cs => cs | NONE => []
End
Definition cl_err_def:
 cl_err = buriCLLowering$VCons (buriCLLowering$VSym "simple-error") (buriCLLowering$VCons (buriCLLowering$VStr "condition failure") buriCLLowering$VNil)
End
Definition clauses_t_def:
 clauses_t pre fin = buriCLWrappers$SL (pre ++ [buriCLWrappers$SL [buriCLLowering$VSym "T";fin]])
End
Definition no_true_cl_def:
 (no_true_cl buriCLLowering$VNil = T) /\
 (no_true_cl (buriCLLowering$VCons (buriCLLowering$VCons t (buriCLLowering$VCons b buriCLLowering$VNil)) rest) = (t <> buriCLLowering$VSym "true" /\ no_true_cl rest)) /\
 (no_true_cl _ = F)
End
Definition pair_clause_def:
 pair_clause c = (?t b. c = buriCLWrappers$SL [t;b])
End

val goals = [
("patch_admission_exact", ``!L. admitted_patch L = T ==>
   ps_package L = expected_package /\ ps_optimise L = expected_optimise_p /\ ps_sequence L = expected_sequence /\
   ps_emit_cond L = expected_emit_cond /\ ps_emit_cond_clauses L = expected_emit_cond_clauses_p /\
   ps_stock_cond L = expected_emit_cond_clauses_stock``),
 ("compile_expected_patch", ``compile_patch expected_patch = SOME expected_pair``),
 ("admitted_patch_defs", ``!L. admitted_patch L = T ==> patch_defs L = expected_pair``),
 ("apply_clauses_p_sound", ``!sym call cs vals r. apply_clauses_p sym call cs vals = LOk r ==>
   ?c s. MEM c cs /\ match_pats (c_pats c) vals [] = MOk s /\
   guard_holds_p sym call s (c_guard c) /\ eval_p sym call s (c_rhs c) = LOk r``),
 ("assoc_opt_p", ``buriCLLowering$assoc OPT patched_defs = SOME opt_clauses_p``),
 ("assoc_seq_p", ``buriCLLowering$assoc SEQ patched_defs = SOME seq_clauses_p``),
 ("assoc_ecc_p", ``buriCLLowering$assoc ECC patched_defs = SOME ecc_clauses_p``),
 ("run_p_S", ``!sym n ce f vals. run_p sym (SUC n) patched_defs ce f vals =
   case buriCLLowering$assoc f patched_defs of
     SOME cs => apply_clauses_p sym (callf_p sym n ce) cs vals | NONE => LUnsupported``),
 ("patched_optimise_sound", ``!prim other. primitive_contracts prim ==>
   !sym. (!v. sym v = T ==> symbolic v = T) ==> !ce n.
   (!v r. run_p sym n patched_defs ce OPT [v] = LOk r ==> OptEquiv prim other v r) /\
   (!v r. run_p sym n patched_defs ce SEQ [v] = LOk r ==> seq_ok prim other v r)``),
 ("patched_cond_final_t", ``!sym ce n cs sc r.
   run_p sym n patched_defs ce ECC [cs;sc] = LOk r ==>
   ?pre fin. r = clauses_t pre fin /\ EVERY pair_clause pre /\ (no_true_cl cs ==> ce cl_err sc = LOk fin)``),
 ("cond_reaches_t", ``!h env m pre fin.
   EVERY (λc. ?t b. c = buriCLWrappers$SL [t;b] /\ ceval (SUC (SUC m)) h env t = CRet VNil) pre ==>
   ceval (SUC (SUC (SUC m))) h env (VCons (VSym "COND") (clauses_t pre fin)) =
   ceval (SUC (SUC m)) h env fin``),
 ("patched_cond_profile", ``!sym ce n cs sc r fin h env m pre.
   run_p sym n patched_defs ce ECC [cs;sc] = LOk r ==> no_true_cl cs ==> ce cl_err sc = LOk fin ==>
   r = clauses_t pre fin ==>
   EVERY (λc. ?t b. c = buriCLWrappers$SL [t;b] /\ ceval (SUC (SUC m)) h env t = CRet VNil) pre ==>
   ceval (SUC (SUC (SUC m))) h env (VCons (VSym "COND") r) = ceval (SUC (SUC m)) h env fin``),
 ("stock_cond_empty", ``!sym ce sc. run_p sym 3 stock_cond_defs ce ECC [VNil;sc] = LOk VNil``),
 ("stock_cond_false_only", ``!sym ce sc.
   run_p sym 3 stock_cond_defs ce ECC [VCons (VCons (VSym "false") (VCons (VNum "1") VNil)) VNil;sc] = LOk VNil``),
 ("admitted_patch_optimise_sound", ``!L prim other sym ce n v r.
   admitted_patch L = T ==> primitive_contracts prim ==> (!v. sym v = T ==> symbolic v = T) ==>
   run_p sym n (FST (patch_defs L)) ce OPT [v] = LOk r ==> OptEquiv prim other v r``),
 ("admitted_patch_cond_final_t", ``!L sym ce n cs sc r.
   admitted_patch L = T ==> run_p sym n (FST (patch_defs L)) ce ECC [cs;sc] = LOk r ==>
   ?pre fin. r = clauses_t pre fin /\ EVERY pair_clause pre /\ (no_true_cl cs ==> ce cl_err sc = LOk fin)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL CLLoweringPatch." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CLLoweringPatch." goals;
val _ = export_theory();
