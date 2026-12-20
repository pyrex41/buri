open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory pairTheory buriNativeTheory buriObservationTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory
     buriKLMetatheoryTheory buriKLambdaEvaluatorPrimitivesTheory
     buriKLambdaEvaluatorEquationsTheory buriKLambdaEvaluatorCaptureTheory;
val _ = new_theory "buriKLambdaEvaluatorRefinement";
val _ = numLib.prefer_num();

Definition fname_def:
 fname f = of_string ("user:" ++ f)
End
Definition lit_def:
 (lit (RInt z) = ENum (NInt z)) /\
 (lit (RBool b) = EBool b) /\
 (lit (RStr s) = EStr (of_string s)) /\
 (lit (RSym s) = ESym (of_string s)) /\
 (lit RNil = ENil) /\
 (lit (RPair a b) = ECall (of_string "cons") [lit a; lit b]) /\
 (lit _ = ENil)
End
Definition handler_def:
 handler h =
   EApp (ELam (of_string "h") (ELam (of_string "trap")
     (EApp (EVar (of_string "h"))
       [ECall (of_string "error-to-string") [EVar (of_string "trap")]]))) [h]
End
Definition tr_def:
 (tr (TLit d) = lit d) /\
 (tr (TVar x) = EVar (of_string x)) /\
 (tr (TGlobal x) = ECall (fname x) []) /\
 (tr (TLambda x b) = ELam (of_string x) (tr b)) /\
 (tr (TApply f a) = EApp (tr f) [tr a]) /\
 (tr (TLet x a b) = ELet (of_string x) (tr a) (tr b)) /\
 (tr (TIf c a b) = EIf (tr c) (tr a) (tr b)) /\
 (tr (TPrim op args) = ECall (of_string op) (tr_terms args)) /\
 (tr (TRaise e) = ECall (of_string "simple-error") [tr e]) /\
 (tr (TTrap e h) = ETrap (tr e) (handler (tr h))) /\
 (tr (TFreeze e) = EFreeze (tr e)) /\
 (tr (TThaw e) = EApp (tr e) []) /\
 (tr_terms [] = []) /\
 (tr_terms (e::es) = tr e::tr_terms es)
Termination
 WF_REL_TAC `measure (λz. case z of INL e => term_size e | INR es => rv4_size es)` >>
 simp [DB.fetch "buriKLambdaEvaluatorCapture" "rv_size_def"]
End
Definition tr_rv_def:
 (tr_rv (RInt z) = VNum (NInt z)) /\
 (tr_rv (RBool b) = VBool b) /\
 (tr_rv (RStr s) = VStr (of_string s)) /\
 (tr_rv (RSym s) = VSym (of_string s)) /\
 (tr_rv RNil = VNil) /\
 (tr_rv (RPair a d) = VCons (tr_rv a) (tr_rv d)) /\
 (tr_rv (RClosure x e env) = VLam (of_string x) (tr e) (tr_env env)) /\
 (tr_rv (RFunction f args) = VPartial (fname f) (tr_values args)) /\
 (tr_rv (RThunk e env) = VFrozen (tr e) (tr_env env)) /\
 (tr_env [] = []) /\
 (tr_env ((x,v)::xs) = (of_string x,tr_rv v)::tr_env xs) /\
 (tr_values [] = []) /\
 (tr_values (v::vs) = tr_rv v::tr_values vs)
Termination
 WF_REL_TAC `measure (λz. case z of
   INL v => rv_size v
 | INR (INL xs) => rv1_size xs
 | INR (INR vs) => rv3_size vs)` >>
 simp [DB.fetch "buriKLambdaEvaluatorCapture" "rv_size_def"]
End

Definition prim_of_def:
 prim_of opr =
   if opr = "+" then SOME PAdd else if opr = "-" then SOME PSub
   else if opr = "*" then SOME PMul else if opr = "<" then SOME PLt
   else if opr = "=" then SOME PEqual else if opr = "cons" then SOME PCons
   else if opr = "hd" then SOME PHd else if opr = "tl" then SOME PTl
   else if opr = "cons?" then SOME PConsP else if opr = "number?" then SOME PNumberP
   else if opr = "string?" then SOME PStringP else NONE
End
Definition prim_ok_def:
 prim_ok opr n = case prim_of opr of SOME p => prim_arity p = n | NONE => F
End
Definition sub_def:
 (sub (TLit d) = buriKLambdaEvaluatorPrimitives$data d) /\
 (sub (TVar x) = T) /\
 (sub (TLambda x b) = sub b) /\
 (sub (TApply f a) = (sub f /\ sub a)) /\
 (sub (TLet x a b) = (sub a /\ sub b)) /\
 (sub (TIf c a b) = (sub c /\ sub a /\ sub b)) /\
 (sub (TPrim opr args) = (prim_ok opr (LENGTH args) /\ sub_terms args)) /\
 (sub (TRaise e) = sub e) /\
 (sub (TTrap e h) = (sub e /\ sub h)) /\
 (sub (TGlobal x) = F) /\
 (sub (TFreeze e) = F) /\
 (sub (TThaw e) = F) /\
 (sub_terms [] = T) /\
 (sub_terms (a::args) = (sub a /\ sub_terms args))
Termination
 WF_REL_TAC `measure (λz. case z of INL e => term_size e | INR es => rv4_size es)` >>
 simp [DB.fetch "buriKLambdaEvaluatorCapture" "rv_size_def"]
End
Definition ok_def:
 (ok (RPair a d) = (ok a /\ ok d)) /\
 (ok (RClosure x e env) = (sub e /\ ok_bindings env)) /\
 (ok (RFunction f args) = F) /\
 (ok (RThunk e env) = F) /\
 (ok (RInt z) = T) /\
 (ok (RBool b) = T) /\
 (ok (RStr s) = T) /\
 (ok (RSym s) = T) /\
 (ok RNil = T) /\
 (ok_bindings [] = T) /\
 (ok_bindings ((x,v)::env) = (ok v /\ ok_bindings env))
Termination
 WF_REL_TAC `measure (λz. case z of INL v => rv_size v | INR env => rv1_size env)` >>
 simp [DB.fetch "buriKLambdaEvaluatorCapture" "rv_size_def"]
End
Definition okenv_def:
 okenv (env:(string # rv) list) = EVERY (λp. ok (SND p)) env
End
Definition pure_def:
 pure (P:profile) =
   (P.stack_limit = NONE /\
    P.sys_message XNotBoolean = buriKLSyntax$of_string "nonboolean-condition" /\
    P.sys_message XNotCallable = buriKLSyntax$of_string "not-callable" /\
    (!y. P.sys_message (XUnboundVar y) = buriKLSyntax$of_string "unbound-variable") /\
    P.sys_message (XPrim PSimpleError) = buriKLSyntax$of_string "error-message-not-string" /\
    (!p. p <> PSimpleError ==> P.sys_message (XPrim p) = buriKLSyntax$of_string "primitive-domain-or-arity"))
End
Definition prim_table_def:
 prim_table =
   [("+",PAdd);("-",PSub);("*",PMul);("<",PLt);("=",PEqual);("cons",PCons);
    ("hd",PHd);("tl",PTl);("cons?",PConsP);("number?",PNumberP);("string?",PStringP);
    ("simple-error",PSimpleError);("error-to-string",PErrorToString)]
End
Definition prims_def:
 prims (s:store) = (!opr p. MEM (opr,p) prim_table ==>
   buriKLValue$lookup (buriKLSyntax$of_string opr) s.gfuns = SOME (FPrim p))
End
Definition pure_profile_def:
 pure_profile =
   <| inexact_op := (λa b c. NONE); inexact_cmp := (λa b c. F);
      int_div_inexact := (λa b. NInt 0); float_text := (λa. []);
      str_other := (λa. NONE);
      sys_message := (λx. case x of
          XNotBoolean => buriKLSyntax$of_string "nonboolean-condition"
        | XNotCallable => buriKLSyntax$of_string "not-callable"
        | XUnboundVar y => buriKLSyntax$of_string "unbound-variable"
        | XPrim PSimpleError => buriKLSyntax$of_string "error-message-not-string"
        | XPrim p => buriKLSyntax$of_string "primitive-domain-or-arity"
        | _ => []);
      absvector_fill := buriKLValue$VNil; time_value := (λa b. NONE);
      stack_limit := NONE; heap_limit := NONE |>
End
Definition prim_store_def:
 prim_store = <| heap := []; gvals := [];
                 gfuns := MAP (λp. (buriKLSyntax$of_string (FST p),FPrim (SND p))) prim_table |>
End
Definition exn_class_def:
 exn_class m x =
   (x = XUser (buriKLSyntax$of_string m) \/
    (m = "unbound-variable" /\ (?y. x = XUnboundVar y)) \/
    (m = "nonboolean-condition" /\ x = XNotBoolean) \/
    (m = "not-callable" /\ x = XNotCallable) \/
    (m = "error-message-not-string" /\ x = XPrim PSimpleError) \/
    (m = "primitive-domain-or-arity" /\ (?p. x = XPrim p /\ p <> PSimpleError)))
End
Definition error_text_def:
 error_text (P:profile) x = case x of XUser t => t | _ => P.sys_message x
End
Inductive taus:
 (!P c. taus P c c) /\
 (!P c c' c''. buriKLControl$next P c = MTau c' /\ taus P c' c'' ==> taus P c c'')
End

Definition reaches_def:
 reaches P c w k s =
   (case w of
      WRet v => taus P c <|ctl := Ret (tr_rv v); kont := k; mem := s|>
    | WRaise m => (?x. exn_class m x /\ taus P c <|ctl := Throw x; kont := k; mem := s|>)
    | WBudget => T
    | WUnsupported => T)
End

Definition notret_def:
 notret w = (case w of WRet v => F | _ => T)
End

Definition ev_def:
 ev P s e env w =
   (!k. reaches P <|ctl := Eval (tr_env env) (tr e); kont := k; mem := s|> w k s)
End

Definition ap_def:
 ap P s f a w =
   (!k. case w of
      WRet v => (?c. buriKLControl$apply_value P (tr_rv f) [tr_rv a] k s = MTau c /\
                     reaches P c w k s)
    | WRaise m => (?c. buriKLControl$apply_value P (tr_rv f) [tr_rv a] k s = MTau c /\
                       reaches P c w k s)
    | WBudget => T
    | WUnsupported => T)
End

Definition argsr_def:
 argsr P s es env a =
   (case a of
      AVals vs =>
        (!k f done e1 es'. es = e1::es' ==>
          ?c. taus P <|ctl := Eval (tr_env env) (tr e1);
                       kont := KCallArgs f done (MAP tr es') (tr_env env)::k;
                       mem := s|> c /\
              buriKLControl$next P c = buriKLControl$call_named P f (REVERSE done ++ MAP tr_rv vs) k s)
    | AFail (WRaise m) =>
        (!k f done e1 es'. es = e1::es' ==>
          ?x. exn_class m x /\
              taus P <|ctl := Eval (tr_env env) (tr e1);
                       kont := KCallArgs f done (MAP tr es') (tr_env env)::k;
                       mem := s|> <|ctl := Throw x; kont := k; mem := s|>)
    | AFail (WRet v) => F
    | AFail WBudget => T
    | AFail WUnsupported => T)
End

Definition Gd_def:
 Gd e env w = (!P s. pure P ==> prims s ==> ev P s e env w)
End

Definition Ga_def:
 Ga f a w = (!P s. pure P ==> prims s ==> ap P s f a w)
End

Definition Gargs_def:
 Gargs es env a = (!P s. pure P ==> prims s ==> argsr P s es env a)
End

Definition ok_verdict_def:
 ok_verdict w = (case w of WRet v => ok v | _ => T)
End

Definition ok_args_def:
 ok_args a = (case a of AVals vs => EVERY ok vs | AFail w => notret w)
End

Definition len_args_def:
 len_args (es:buriKLambdaEvaluatorCapture$term list) a =
   (case a of AVals vs => LENGTH vs = LENGTH es | AFail _ => es <> [])
End

Definition Seval_def:
 Seval k =
  (!D e env z r. sub e ==> okenv env ==>
    buriKLambdaEvaluatorCapture$ask k "kl:buri.eval"
      [D; enc_term e; enc_env env; buriNative$Integer z] = SOME r ==>
    ?w. r = enc_verdict w /\ ok_verdict w /\ Gd e env w)
End

Definition Sapply_def:
 Sapply k =
  (!D f a z r. ok f ==> ok a ==>
    buriKLambdaEvaluatorCapture$ask k "kl:buri.apply-value"
      [D; enc f; enc a; buriNative$Integer z] = SOME r ==>
    ?w. r = enc_verdict w /\ ok_verdict w /\ Ga f a w)
End

Definition Sargs_def:
 Sargs k =
  (!D es env z r. EVERY sub es ==> okenv env ==>
    buriKLambdaEvaluatorCapture$ask k "kl:buri.eval-args"
      [D; buriNative$L (MAP enc_term es); enc_env env; buriNative$Integer z] = SOME r ==>
    ?a. r = enc_args a /\ ok_args a /\ len_args es a /\ Gargs es env a)
End

Definition env_none_def:
 env_none (w:unit) (q:request) = (buriObservation$RClosed, ())
End

Definition quiet_def:
 quiet (w:unit) = (NONE:env_event option)
End

Definition still_def:
 still (w:unit) = w
End

Definition krun_def:
 krun P = buriKLMetatheory$run P env_none quiet still
End

Definition kbehaves_def:
 kbehaves P c b <=>
   buriObservation$behaves (buriKLMetatheory$rstep P env_none quiet still)
     (buriKLMetatheory$cfinal P) (c, ()) b
End

Definition guard_handler_def:
 guard_handler =
   buriNative$Call "Z5997" [buriNative$Call "else" [buriNative$Call "list"
     [buriNative$Lit (buriNative$Symbol "unknown");
      buriNative$Lit (buriNative$Symbol "host-error")]]]
End

Definition rejected_def:
 rejected = buriNative$L [buriNative$Symbol "rejected";
                          buriNative$Symbol "unsupported-or-malformed-program"]
End

val goals = [
("text_eqb_of_string", ``!s t.
   text_eqb (buriKLSyntax$of_string s) (buriKLSyntax$of_string t) = (s = t)``),
 ("lookup_tr", ``!x env.
   buriKLValue$lookup (buriKLSyntax$of_string x) (tr_env env) =
   OPTION_MAP tr_rv (buriKLambdaEvaluatorCapture$assoc x env)``),
 ("okenv_fold", ``!env.
   FOLDR (λp acc. ok (SND p) /\ acc) T env <=> okenv env``),
 ("sub_fold", ``!es.
   FOLDR (λa acc. sub a /\ acc) T es <=> EVERY sub es``),
("data_ok", ``!d. buriKLambdaEvaluatorPrimitives$data d ==> ok d``),
 ("assoc_ok", ``!x env v. okenv env ==>
    buriKLambdaEvaluatorCapture$assoc x env = SOME v ==> ok v``),
 ("pure_profile_ok", ``pure pure_profile``),
 ("prim_store_ok", ``prims prim_store``),
 ("class_text", ``!P m x. pure P ==> exn_class m x ==>
    error_text P x = buriKLSyntax$of_string m``),
 ("taus_trans", ``!P a b c. taus P a b ==> taus P b c ==> taus P a c``),
 ("Hst", ``!P s. pure P ==> prims s ==> P.stack_limit = NONE``),
 ("Lp", ``!P s. pure P ==> prims s ==>
    !op p. MEM (op,p) prim_table ==>
    buriKLValue$lookup (buriKLSyntax$of_string op) s.gfuns = SOME (FPrim p)``),
("call_prim", ``!P s. pure P ==> prims s ==>
   !op p args k. MEM (op,p) prim_table ==> LENGTH args = prim_arity p ==>
   buriKLControl$call_named P (buriKLSyntax$of_string op) args k s =
   buriKLControl$prim_move P p args [] k s``),
 ("reaches_step", ``!P s. pure P ==> prims s ==>
   !c c' w k. buriKLControl$next P c = MTau c' ==>
   reaches P c' w k s ==> reaches P c w k s``),
 ("reaches_taus", ``!P s. pure P ==> prims s ==>
   !c c' w k. taus P c c' ==> reaches P c' w k s ==> reaches P c w k s``),
 ("reaches_ret", ``!P s. pure P ==> prims s ==>
   !c v f k1 k c' w. reaches P c (WRet v) (f::k1) s ==>
   buriKLControl$next P <|ctl := Ret (tr_rv v); kont := f::k1; mem := s|> = MTau c' ==>
   reaches P c' w k s ==> reaches P c w k s``),
("reaches_fail", ``!P s. pure P ==> prims s ==>
    !c w f k. notret w ==> (!h rho. f <> KTrap h rho) ==>
    reaches P c w (f::k) s ==> reaches P c w k s``),
 ("m_lit", ``!P s. pure P ==> prims s ==>
    !d rho k. buriKLambdaEvaluatorPrimitives$data d ==>
    taus P <|ctl := Eval rho (lit d); kont := k; mem := s|>
           <|ctl := Ret (tr_rv d); kont := k; mem := s|>``),
 ("m_var", ``!P s. pure P ==> prims s ==>
    !x env k. reaches P
      <|ctl := Eval (tr_env env) (EVar (buriKLSyntax$of_string x)); kont := k; mem := s|>
      (case buriKLambdaEvaluatorCapture$assoc x env of
         SOME v => WRet v | NONE => WRaise "unbound-variable") k s``),
 ("raise_here", ``!P s. pure P ==> prims s ==>
    !m x k. exn_class m x ==>
    reaches P <|ctl := Throw x; kont := k; mem := s|> (WRaise m) k s``),
 ("m_lambda", ``!P s. pure P ==> prims s ==>
    !x b env. ev P s (TLambda x b) env (WRet (RClosure x b env))``),
 ("m_let_ret", ``!P s. pure P ==> prims s ==>
    !x a b env v w. ev P s a env (WRet v) ==> ev P s b ((x,v)::env) w ==>
    ev P s (TLet x a b) env w``),
 ("m_let_fail", ``!P s. pure P ==> prims s ==>
    !x a b env w. notret w ==> ev P s a env w ==> ev P s (TLet x a b) env w``),
 ("m_if_bool", ``!P s. pure P ==> prims s ==>
    !c a b env bv w. ev P s c env (WRet (RBool bv)) ==>
    ev P s (if bv then a else b) env w ==> ev P s (TIf c a b) env w``),
("m_if_nonbool", ``!P s. pure P ==> prims s ==> !c a b env v.
   (!bv. v <> RBool bv) ==> ev P s c env (WRet v) ==>
   ev P s (TIf c a b) env (WRaise "nonboolean-condition")``),
 ("m_if_fail", ``!P s. pure P ==> prims s ==> !c a b env w.
   notret w ==> ev P s c env w ==> ev P s (TIf c a b) env w``),
 ("m_app_ret", ``!P s. pure P ==> prims s ==> !f a env fv av w.
   ev P s f env (WRet fv) ==> ev P s a env (WRet av) ==> ap P s fv av w ==>
   ev P s (TApply f a) env w``),
 ("m_app_fail1", ``!P s. pure P ==> prims s ==> !f a env w.
   notret w ==> ev P s f env w ==> ev P s (TApply f a) env w``),
 ("m_app_fail2", ``!P s. pure P ==> prims s ==> !f a env fv w.
   notret w ==> ev P s f env (WRet fv) ==> ev P s a env w ==>
   ev P s (TApply f a) env w``),
 ("ap_closure", ``!P s. pure P ==> prims s ==> !x e env a w.
   ev P s e ((x,a)::env) w ==> ap P s (RClosure x e env) a w``),
 ("ap_noncallable", ``!P s. pure P ==> prims s ==> !f a.
   (!x e env. f <> RClosure x e env) ==>
   (!g args. f <> RFunction g args) ==>
   (!e env. f <> RThunk e env) ==>
   ap P s f a (WRaise "not-callable")``),
 ("m_raise_str", ``!P s. pure P ==> prims s ==> !e env t.
   ev P s e env (WRet (RStr t)) ==> ev P s (TRaise e) env (WRaise t)``),
("m_raise_nonstr",
  ``!P s. pure P ==> prims s ==>
    !e env v. (!t. v <> RStr t) ==> ev P s e env (WRet v) ==>
      ev P s (TRaise e) env (WRaise "error-message-not-string")``),
 ("m_raise_fail",
  ``!P s. pure P ==> prims s ==>
    !e env w. notret w ==> ev P s e env w ==> ev P s (TRaise e) env w``),
 ("m_trap_ret",
  ``!P s. pure P ==> prims s ==>
    !e h env v. ev P s e env (WRet v) ==> ev P s (TTrap e h) env (WRet v)``),
 ("m_trap_other",
  ``!P s. pure P ==> prims s ==>
    !e h env w. (w = WBudget \/ w = WUnsupported) ==> ev P s (TTrap e h) env w``),
("m_trap_raise_ret", ``!P s. pure P ==> prims s ==>
   !e h env m hv w. ev P s e env (WRaise m) ==> ev P s h env (WRet hv) ==>
   ap P s hv (RStr m) w ==> ev P s (TTrap e h) env w``),
 ("m_trap_raise_fail", ``!P s. pure P ==> prims s ==>
   !e h env m w. notret w ==> ev P s e env (WRaise m) ==> ev P s h env w ==>
   ev P s (TTrap e h) env w``),
 ("args_ret", ``!P s. pure P ==> prims s ==>
   !e1 es env v vs. ev P s e1 env (WRet v) ==>
   (case es of [] => vs = [] | _ => argsr P s es env (AVals vs)) ==>
   argsr P s (e1::es) env (AVals (v::vs))``),
 ("args_fail1", ``!P s. pure P ==> prims s ==>
   !e1 es env m. ev P s e1 env (WRaise m) ==>
   argsr P s (e1::es) env (AFail (WRaise m))``),
 ("args_fail2", ``!P s. pure P ==> prims s ==>
   !e1 e2 es env v m. ev P s e1 env (WRet v) ==>
   argsr P s (e2::es) env (AFail (WRaise m)) ==>
   argsr P s (e1::e2::es) env (AFail (WRaise m))``),
 ("m_prim_vals", ``!P s. pure P ==> prims s ==>
   !op es env vs w. es <> [] ==> argsr P s es env (AVals vs) ==>
   (!k. ?c. buriKLControl$call_named P (buriKLSyntax$of_string op) (MAP tr_rv vs) k s = MTau c /\
            reaches P c w k s) ==>
   ev P s (TPrim op es) env w``),
 ("m_prim_fail", ``!P s. pure P ==> prims s ==>
   !op es env m. es <> [] ==> argsr P s es env (AFail (WRaise m)) ==>
   ev P s (TPrim op es) env (WRaise m)``),
 ("dom_class", ``!P s. pure P ==> prims s ==>
   !p. p <> PSimpleError ==> exn_class "primitive-domain-or-arity" (XPrim p)``),
("kl_prim", ``!P s. pure P ==> prims s ==>
   !op p vs k. MEM op ["+";"-";"*";"<";"cons";"hd";"tl";"cons?";"number?";"string?"] ==>
     prim_of op = SOME p ==> LENGTH vs = buriKLSyntax$prim_arity p ==>
     ?c. buriKLControl$call_named P (of_string op) (MAP tr_rv vs) k s = MTau c /\
         reaches P c (buriKLambdaEvaluatorPrimitives$prim_spec op vs) k s``),
 ("eq_depth_cons", ``!P s. pure P ==> prims s ==>
   !h n a1 a2 b1 b2.
     buriKLValue$eq_depth P h (SUC n) (VCons a1 a2) (VCons b1 b2) =
       (case buriKLValue$eq_depth P h (SUC n) a1 b1 of
          SOME T => buriKLValue$eq_depth P h (SUC n) a2 b2
        | SOME F => SOME F
        | NONE => NONE)``),
 ("kl_eq_data", ``!P s. pure P ==> prims s ==>
   !a b h. buriKLambdaEvaluatorPrimitives$data a ==>
     buriKLambdaEvaluatorPrimitives$data b ==>
     buriKLValue$kl_eq P h (tr_rv a) (tr_rv b) =
       SOME (buriNative$same (buriKLambdaEvaluatorCapture$enc a) (buriKLambdaEvaluatorCapture$enc b))``),
 ("kl_eq_tr", ``!P s. pure P ==> prims s ==>
   !a b h. buriKLValue$kl_eq P h (tr_rv a) (tr_rv b) =
     buriKLambdaEvaluatorPrimitives$eqv a b``),
("kl_prim_equal_tr", ``!P s. pure P ==> prims s ==> !a b k.
   case buriKLambdaEvaluatorPrimitives$eqv a b of
     SOME x => (?c. buriKLControl$call_named P (buriKLSyntax$of_string "=")
                       (MAP tr_rv [a;b]) k s = MTau c /\
                     reaches P c (WRet (RBool x)) k s)
   | NONE => buriKLControl$next P
       <|ctl := Ret (tr_rv b);
         kont := KCallArgs (buriKLSyntax$of_string "=") [tr_rv a] [] (tr_env []) :: k;
         mem := s|> =
       MTau <|ctl := buriKLControl$Wrong (buriKLParse$kw "equality-undefined");
              kont := k; mem := s|>``),
 ("kl_prim_equal", ``!P s. pure P ==> prims s ==> !a b k.
   buriKLambdaEvaluatorPrimitives$data a ==> buriKLambdaEvaluatorPrimitives$data b ==>
   ?c. buriKLControl$call_named P (buriKLSyntax$of_string "=") (MAP tr_rv [a;b]) k s = MTau c /\
       reaches P c (WRet (RBool (buriNative$same (enc a) (enc b)))) k s``),
 ("prim_cases", ``!op p. prim_of op = SOME p ==>
   (MEM op ["+";"-";"*";"<";"cons"] /\ prim_arity p = 2) \/
   (MEM op ["hd";"tl";"cons?";"number?";"string?"] /\ prim_arity p = 1) \/
   (op = "=" /\ p = PEqual)``),
 ("prim_table_in", ``!op p. prim_of op = SOME p ==> MEM (op,p) prim_table``),
 ("prim_spec_ok", ``!op vs. EVERY ok vs ==>
   MEM op ["+";"-";"*";"<";"cons";"hd";"tl";"cons?";"number?";"string?"] ==>
   ok_verdict (buriKLambdaEvaluatorPrimitives$prim_spec op vs)``),
 ("step_all", ``!j. (!i. i <= j ==> Seval i /\ Sapply i /\ Sargs i) ==>
   Seval (SUC j) /\ Sapply (SUC j) /\ Sargs (SUC j)``),
 ("all_fuel", ``!n i. i <= n ==> Seval i /\ Sapply i /\ Sargs i``),
 ("taus_star", ``!P c c'. taus P c c' ==>
   buriObservation$star (buriKLMetatheory$rstep P env_none quiet still) (c,()) [] (c',())``),
("taus_run", ``!P c c' $o. taus P c c' ==> buriKLControl$next P c' = MFinal $o ==> ?m. krun P m c () = VDone [] $o``),
 ("klambda_refines", ``!n D e z r. sub e ==>
   buriNative$run n buriKLambdaEvaluatorCapture$program "kl:buri.eval"
     [D;enc_term e;enc_env [];buriNative$Integer z] = buriNative$Returned r ==>
   ?w. r = enc_verdict w /\ ok_verdict w /\
   !P s. pure P ==> prims s ==>
   (case w of
      WRet v => (?m. krun P m <|ctl := Eval [] (tr e); kont := []; mem := s|> () = VDone [] (Normal (tr_rv v)))
    | WRaise msg => (?x m. exn_class msg x /\ krun P m <|ctl := Eval [] (tr e); kont := []; mem := s|> () = VDone [] (Error x))
    | WBudget => T | WUnsupported => T)``),
 ("env_none_deterministic", ``buriKLMetatheory$oracle_deterministic (buriKLMetatheory$graph env_none)``),
 ("klambda_decided_terminates", ``!n D e z r. sub e ==>
   buriNative$run n buriKLambdaEvaluatorCapture$program "kl:buri.eval"
     [D;enc_term e;enc_env [];buriNative$Integer z] = buriNative$Returned r ==>
   ?w. r = enc_verdict w /\ !P s. pure P ==> prims s ==>
   (case w of
      WRet v => (kbehaves P <|ctl := Eval [] (tr e); kont := []; mem := s|> (Terminates [] (Normal (tr_rv v))) /\
                 !t. ~kbehaves P <|ctl := Eval [] (tr e); kont := []; mem := s|> (Diverges t))
    | WRaise msg => (?x. exn_class msg x /\ kbehaves P <|ctl := Eval [] (tr e); kont := []; mem := s|> (Terminates [] (Error x)) /\
                 !t. ~kbehaves P <|ctl := Eval [] (tr e); kont := []; mem := s|> (Diverges t))
    | WBudget => T | WUnsupported => T)``),
 ("klambda_refines_open", ``!k D e env z r. sub e ==> okenv env ==>
   buriKLambdaEvaluatorCapture$ask k "kl:buri.eval"
     [D;enc_term e;enc_env env;buriNative$Integer z] = SOME r ==>
   ?w. r = enc_verdict w /\ ok_verdict w /\
   !P s kont. pure P ==> prims s ==>
     reaches P <|ctl := Eval (tr_env env) (tr e); kont := kont; mem := s|> w kont s``),
 ("evaluate_shape", ``?admissionExpr.
   buriNative$params d_evaluate = ["V5994";"V5995";"V5996"] /\
   buriNative$body d_evaluate = buriNative$Call "guard" [guard_handler;
     buriNative$If admissionExpr
      (buriNative$Call "kl:buri.eval" [buriNative$Var "V5994";buriNative$Var "V5995";
        buriNative$Lit buriNative$Nil;buriNative$Var "V5996"])
      (buriNative$Call "list" [buriNative$Lit (buriNative$Symbol "rejected");
        buriNative$Lit (buriNative$Symbol "unsupported-or-malformed-program")])]``),
 ("evaluate_body_refines", ``!k admissionExpr D e z r. sub e ==>
   buriEqualityInductionOracle$step buriKLambdaEvaluatorCapture$defined
     (buriKLambdaEvaluatorCapture$ask k)
     (buriNative$arguments ["V5994";"V5995";"V5996"] [D;enc_term e;buriNative$Integer z])
     (buriNative$If admissionExpr
      (buriNative$Call "kl:buri.eval" [buriNative$Var "V5994";buriNative$Var "V5995";
        buriNative$Lit buriNative$Nil;buriNative$Var "V5996"])
      (buriNative$Call "list" [buriNative$Lit (buriNative$Symbol "rejected");
        buriNative$Lit (buriNative$Symbol "unsupported-or-malformed-program")])) = SOME r ==>
   r = rejected \/ ?w. r = enc_verdict w /\ ok_verdict w /\
   !P s kont. pure P ==> prims s ==>
     reaches P <|ctl := Eval [] (tr e); kont := kont; mem := s|> w kont s``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLambdaEvaluatorRefinement.KLambdaEvaluatorRefinement." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLambdaEvaluatorRefinement.KLambdaEvaluatorRefinement." goals;
val _ = export_theory();
