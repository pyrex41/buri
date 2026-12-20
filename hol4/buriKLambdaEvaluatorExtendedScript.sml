open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory pairTheory buriNativeTheory buriObservationTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory
     buriKLMetatheoryTheory buriKLambdaEvaluatorPrimitivesTheory
     buriKLambdaEvaluatorEquationsTheory buriKLambdaEvaluatorCaptureTheory
     buriKLambdaEvaluatorGlobalTheory buriKLambdaEvaluatorRefinementTheory;
val _ = new_theory "buriKLambdaEvaluatorExtended";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["notret","ev","ap","argsr","Gd","Ga","Gargs","Seval","Sapply","Sargs"];

Definition sub2_def:
 (sub2 (TLit d) = buriKLambdaEvaluatorPrimitives$data d) /\
 (sub2 (TVar x) = T) /\
 (sub2 (TGlobal x) = T) /\
 (sub2 (TLambda x b) = sub2 b) /\
 (sub2 (TApply f a) = (sub2 f /\ sub2 a)) /\
 (sub2 (TLet x a b) = (sub2 a /\ sub2 b)) /\
 (sub2 (TIf c a b) = (sub2 c /\ sub2 a /\ sub2 b)) /\
 (sub2 (TPrim opr args) =
    (buriKLambdaEvaluatorRefinement$prim_ok opr (LENGTH args) /\ sub2_terms args)) /\
 (sub2 (TRaise e) = sub2 e) /\
 (sub2 (TTrap e h) = (sub2 e /\ sub2 h)) /\
 (sub2 (TFreeze e) = sub2 e) /\
 (sub2 (TThaw e) = sub2 e) /\
 (sub2_terms [] = T) /\
 (sub2_terms (a::args) = (sub2 a /\ sub2_terms args))
Termination
 WF_REL_TAC `measure (λz. case z of INL e => term_size e | INR es => rv4_size es)` >>
 simp [DB.fetch "buriKLambdaEvaluatorCapture" "rv_size_def"]
End

Definition ds_ok_def:
 ds_ok (ds:((string # string list) # term) list) =
   EVERY (λ((n,ps),b). ps <> [] /\ sub2 b) ds
End

Definition ok2_def:
 (ok2 ds (RPair a d) = (ok2 ds a /\ ok2 ds d)) /\
 (ok2 ds (RClosure x e env) = (sub2 e /\ ok2_bindings ds env)) /\
 (ok2 ds (RThunk e env) = (sub2 e /\ ok2_bindings ds env)) /\
 (ok2 ds (RFunction f args) =
    ((?ps b. buriKLambdaEvaluatorGlobal$find_def f ds = SOME (ps,b) /\
             LENGTH args < LENGTH ps) /\ ok2_values ds args)) /\
 (ok2 ds (RInt z) = T) /\
 (ok2 ds (RBool b) = T) /\
 (ok2 ds (RStr s) = T) /\
 (ok2 ds (RSym s) = T) /\
 (ok2 ds RNil = T) /\
 (ok2_bindings ds [] = T) /\
 (ok2_bindings ds ((x,v)::env) = (ok2 ds v /\ ok2_bindings ds env)) /\
 (ok2_values ds [] = T) /\
 (ok2_values ds (v::vs) = (ok2 ds v /\ ok2_values ds vs))
Termination
 WF_REL_TAC `measure (λz. case z of
   INL (ds,v) => rv_size v
 | INR (INL (ds,env)) => rv1_size env
 | INR (INR (ds,vs)) => rv3_size vs)` >>
 simp [DB.fetch "buriKLambdaEvaluatorCapture" "rv_size_def"]
End

Definition okenv2_def:
 okenv2 ds (env:(string # rv) list) = EVERY (λp. ok2 ds (SND p)) env
End

Definition pure2_def:
 pure2 (P:profile) =
   (buriKLambdaEvaluatorRefinement$pure P /\
    P.sys_message XArity = buriKLSyntax$of_string "arity" /\
    (!y. P.sys_message (XUndefinedFun y) = buriKLSyntax$of_string "unbound-function"))
End
Definition exn2_def:
 exn2 m x =
   (buriKLambdaEvaluatorRefinement$exn_class m x \/
    (m = "arity" /\ x = XArity) \/
    (m = "unbound-function" /\ (?y. x = XUndefinedFun y)))
End
Definition tr_fundef_def:
 (tr_fundef (SOME (ps,b)) =
   SOME (FUser (MAP buriKLSyntax$of_string ps) (buriKLambdaEvaluatorRefinement$tr b))) /\
 (tr_fundef NONE = NONE)
End
Definition defs_def:
 defs (s:store) ds =
   (!x. buriKLValue$lookup (buriKLambdaEvaluatorRefinement$fname x) s.gfuns =
        tr_fundef (buriKLambdaEvaluatorGlobal$find_def x ds))
End
Definition pure2_profile_def:
 pure2_profile =
   <| inexact_op := (λa b c. NONE); inexact_cmp := (λa b c. F);
      int_div_inexact := (λa b. NInt 0); float_text := (λa. []);
      str_other := (λa. NONE);
      sys_message := (λx. case x of
          XNotBoolean => buriKLSyntax$of_string "nonboolean-condition"
        | XNotCallable => buriKLSyntax$of_string "not-callable"
        | XUnboundVar y => buriKLSyntax$of_string "unbound-variable"
        | XPrim PSimpleError => buriKLSyntax$of_string "error-message-not-string"
        | XPrim p => buriKLSyntax$of_string "primitive-domain-or-arity"
        | XArity => buriKLSyntax$of_string "arity"
        | XUndefinedFun y => buriKLSyntax$of_string "unbound-function"
        | _ => []);
      absvector_fill := buriKLValue$VNil; time_value := (λa b. NONE);
      stack_limit := NONE; heap_limit := NONE |>
End
Definition user_entry_def:
 user_entry ((n,ps),b) =
   (buriKLambdaEvaluatorRefinement$fname n,
    FUser (MAP buriKLSyntax$of_string ps) (buriKLambdaEvaluatorRefinement$tr b))
End
Definition defs_store_def:
 defs_store ds =
   <| heap := []; gvals := [];
      gfuns := MAP user_entry ds ++
        MAP (λp. (buriKLSyntax$of_string (FST p),FPrim (SND p)))
          buriKLambdaEvaluatorRefinement$prim_table |>
End

Definition reaches2_def:
 reaches2 P s c w k =
   (case w of
      buriKLambdaEvaluatorCapture$WRet v => buriKLambdaEvaluatorRefinement$taus P c <|ctl := buriKLControl$Ret (buriKLambdaEvaluatorRefinement$tr_rv v); kont := k; mem := s|>
    | buriKLambdaEvaluatorCapture$WRaise m => (?x. exn2 m x /\ buriKLambdaEvaluatorRefinement$taus P c <|ctl := buriKLControl$Throw x; kont := k; mem := s|>)
    | buriKLambdaEvaluatorCapture$WUnsupported => (?k' s'. buriKLambdaEvaluatorRefinement$taus P c
        <|ctl := buriKLControl$Wrong (buriKLParse$kw "equality-undefined"); kont := k'; mem := s'|>)
    | buriKLambdaEvaluatorCapture$WBudget => T)
End

Definition notret_def:
 notret = buriKLambdaEvaluatorRefinement$notret
End

Definition ev_def:
 ev P s e env w =
   (!k. reaches2 P s <|ctl := buriKLControl$Eval (buriKLambdaEvaluatorRefinement$tr_env env) (buriKLambdaEvaluatorRefinement$tr e); kont := k; mem := s|> w k)
End

Definition ap_def:
 ap P s f a w =
   (!k. case w of
      buriKLambdaEvaluatorCapture$WBudget => T
    | _ => (?c. buriKLControl$apply_value P (buriKLambdaEvaluatorRefinement$tr_rv f) [buriKLambdaEvaluatorRefinement$tr_rv a] k s = buriKLControl$MTau c /\ reaches2 P s c w k))
End

Definition th_def:
 th P s f w =
   (!k. case w of
      buriKLambdaEvaluatorCapture$WBudget => T
    | _ => (?c. buriKLControl$apply_value P (buriKLambdaEvaluatorRefinement$tr_rv f) [] k s = buriKLControl$MTau c /\ reaches2 P s c w k))
End

Definition argsr_def:
 argsr P s es env a =
   (case a of
      buriKLambdaEvaluatorCapture$AVals vs =>
        (!k f done e1 es'. es = e1::es' ==>
           ?c. buriKLambdaEvaluatorRefinement$taus P
                 <|ctl := buriKLControl$Eval (buriKLambdaEvaluatorRefinement$tr_env env) (buriKLambdaEvaluatorRefinement$tr e1);
                   kont := buriKLControl$KCallArgs f done (MAP buriKLambdaEvaluatorRefinement$tr es') (buriKLambdaEvaluatorRefinement$tr_env env)::k;
                   mem := s|> c /\
               buriKLControl$next P c = buriKLControl$call_named P f (REVERSE done ++ MAP buriKLambdaEvaluatorRefinement$tr_rv vs) k s)
    | buriKLambdaEvaluatorCapture$AFail w =>
        (notret w /\
         (!k f done e1 es'. es = e1::es' ==>
            reaches2 P s
              <|ctl := buriKLControl$Eval (buriKLambdaEvaluatorRefinement$tr_env env) (buriKLambdaEvaluatorRefinement$tr e1);
                kont := buriKLControl$KCallArgs f done (MAP buriKLambdaEvaluatorRefinement$tr es') (buriKLambdaEvaluatorRefinement$tr_env env)::k;
                mem := s|> w k)))
End

Definition Gd_def:
 Gd ds e env w =
   (!P s. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
     buriKLambdaEvaluatorExtended$ev P s e env w)
End

Definition Ga_def:
 Ga ds f a w =
   (!P s. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
     buriKLambdaEvaluatorExtended$ap P s f a w)
End

Definition Gargs_def:
 Gargs ds es env a =
   (!P s. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
     buriKLambdaEvaluatorExtended$argsr P s es env a)
End

Definition okv_def:
 okv ds w = (case w of buriKLambdaEvaluatorCapture$WRet v => ok2 ds v | _ => T)
End

Definition oka_def:
 oka ds a =
   (case a of
      buriKLambdaEvaluatorCapture$AVals vs => EVERY (ok2 ds) vs
    | buriKLambdaEvaluatorCapture$AFail w => buriKLambdaEvaluatorExtended$notret w)
End

Definition Seval_def:
 Seval ds k =
   (!e env z r. sub2 e ==> okenv2 ds env ==>
     buriKLambdaEvaluatorCapture$ask k "kl:buri.eval"
       [buriKLambdaEvaluatorGlobal$enc_defs ds; buriKLambdaEvaluatorCapture$enc_term e;
        buriKLambdaEvaluatorCapture$enc_env env; buriNative$Integer z] = SOME r ==>
     ?w. r = buriKLambdaEvaluatorCapture$enc_verdict w /\
         okv ds w /\ buriKLambdaEvaluatorExtended$Gd ds e env w)
End

Definition Sapply_def:
 Sapply ds k =
   (!f a z r. ok2 ds f ==> ok2 ds a ==>
     buriKLambdaEvaluatorCapture$ask k "kl:buri.apply-value"
       [buriKLambdaEvaluatorGlobal$enc_defs ds; buriKLambdaEvaluatorCapture$enc f;
        buriKLambdaEvaluatorCapture$enc a; buriNative$Integer z] = SOME r ==>
     ?w. r = buriKLambdaEvaluatorCapture$enc_verdict w /\
         okv ds w /\ buriKLambdaEvaluatorExtended$Ga ds f a w)
End

Definition Sargs_def:
 Sargs ds k =
   (!es env z r. EVERY sub2 es ==> okenv2 ds env ==>
     buriKLambdaEvaluatorCapture$ask k "kl:buri.eval-args"
       [buriKLambdaEvaluatorGlobal$enc_defs ds; buriNative$L (MAP buriKLambdaEvaluatorCapture$enc_term es);
        buriKLambdaEvaluatorCapture$enc_env env; buriNative$Integer z] = SOME r ==>
     ?a. r = buriKLambdaEvaluatorCapture$enc_args a /\ oka ds a /\
         buriKLambdaEvaluatorRefinement$len_args es a /\ buriKLambdaEvaluatorExtended$Gargs ds es env a)
End

val goals = [
("find_def_ok", ``!ds x ps b.
   ds_ok ds ==> buriKLambdaEvaluatorGlobal$find_def x ds = SOME (ps,b) ==>
   ps <> [] /\ sub2 b``),
 ("okenv2_fold", ``!ds env.
   FOLDR (λp acc. ok2 ds (SND p) /\ acc) T env <=> okenv2 ds env``),
 ("oklist_fold", ``!ds vs.
   FOLDR (λa acc. ok2 ds a /\ acc) T vs <=> EVERY (ok2 ds) vs``),
 ("data_ok2", ``!ds d.
   buriKLambdaEvaluatorPrimitives$data d ==> ok2 ds d``),
("assoc_ok2", ``!ds x env v. okenv2 ds env ==>
    buriKLambdaEvaluatorCapture$assoc x env = SOME v ==> ok2 ds v``),
 ("combine_ok2", ``!ds ps vs. EVERY (ok2 ds) vs ==>
    okenv2 ds (ZIP (TAKE (MIN (LENGTH ps) (LENGTH vs)) ps,
                    TAKE (MIN (LENGTH ps) (LENGTH vs)) vs))``),
 ("sub2_fold", ``!es. FOLDR (λa acc. sub2 a /\ acc) T es <=> EVERY sub2 es``),
 ("class_text2", ``!P m x. pure2 P ==> exn2 m x ==>
    buriKLambdaEvaluatorRefinement$error_text P x = buriKLSyntax$of_string m``),
 ("pure2_profile_ok", ``pure2 pure2_profile``),
 ("fname_eqb", ``!x y. buriKLSyntax$text_eqb (buriKLambdaEvaluatorRefinement$fname x)
    (buriKLambdaEvaluatorRefinement$fname y) = (x = y)``),
 ("fname_prim", ``!x op p. MEM (op,p) buriKLambdaEvaluatorRefinement$prim_table ==>
    buriKLSyntax$text_eqb (buriKLSyntax$of_string op) (buriKLambdaEvaluatorRefinement$fname x) = F``),
 ("lookup_app", ``!x (l1:(num list # 'a) list) l2.
    buriKLValue$lookup x (l1 ++ l2) =
    (case buriKLValue$lookup x l1 of SOME v => SOME v | NONE => buriKLValue$lookup x l2)``),
("defs_store_ok", ``!ds. prims (defs_store ds) /\ defs (defs_store ds) ds``),
 ("tr_env_combine", ``!ps vs.
   let n = MIN (LENGTH ps) (LENGTH vs) in
   tr_env (ZIP (TAKE n ps, TAKE n vs)) =
   ZIP (TAKE n (MAP buriKLSyntax$of_string ps), TAKE n (MAP tr_rv vs))``),
 ("Hst", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==> P.stack_limit = NONE``),
 ("call_prim", ``!P s. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==>
   !op p args k. MEM (op,p) buriKLambdaEvaluatorRefinement$prim_table ==>
   LENGTH args = prim_arity p ==>
   buriKLControl$call_named P (buriKLSyntax$of_string op) args k s =
   buriKLControl$prim_move P p args [] k s``),
 ("reaches_step", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !c c' w k. buriKLControl$next P c = MTau c' ==>
   reaches2 P s c' w k ==> reaches2 P s c w k``),
 ("reaches_taus", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !c c' w k. taus P c c' ==> reaches2 P s c' w k ==> reaches2 P s c w k``),
 ("reaches_ret", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !c v f k1 k c' w. reaches2 P s c (WRet v) (f::k1) ==>
   buriKLControl$next P <|ctl := buriKLControl$Ret (tr_rv v); kont := f::k1; mem := s|> = MTau c' ==>
   reaches2 P s c' w k ==> reaches2 P s c w k``),
 ("reaches_fail", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !c w f k. buriKLambdaEvaluatorExtended$notret w ==>
   (!h rho. f <> buriKLControl$KTrap h rho) ==>
   reaches2 P s c w (f::k) ==> reaches2 P s c w k``),
 ("reaches_any", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !c w k k'. (w = WBudget \/ w = WUnsupported) ==>
   reaches2 P s c w k ==> reaches2 P s c w k'``),
("raise_here", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
    !m x k. exn2 m x ==>
    reaches2 P s <|ctl := buriKLControl$Throw x; kont := k; mem := s|> (WRaise m) k``),
 ("m_lit", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
    !d env. buriKLambdaEvaluatorPrimitives$data d ==> ev P s (TLit d) env (WRet d)``),
 ("m_var", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
    !x env. ev P s (TVar x) env
      (case buriKLambdaEvaluatorCapture$assoc x env of
         SOME v => WRet v | NONE => WRaise "unbound-variable")``),
 ("m_lambda", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
    !x b env. ev P s (TLambda x b) env (WRet (RClosure x b env))``),
("m_freeze", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !e env. ev P s (TFreeze e) env (WRet (RThunk e env))``),
 ("m_let_ret", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !x a b env v w. ev P s a env (WRet v) ==> ev P s b ((x,v)::env) w ==>
   ev P s (TLet x a b) env w``),
 ("m_let_fail", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !x a b env w. notret w ==> ev P s a env w ==> ev P s (TLet x a b) env w``),
 ("m_if_bool", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !c a b env bv w. ev P s c env (WRet (RBool bv)) ==>
   ev P s (if bv then a else b) env w ==> ev P s (TIf c a b) env w``),
 ("m_if_nonbool", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !c a b env v. (!bv. v <> RBool bv) ==> ev P s c env (WRet v) ==>
   ev P s (TIf c a b) env (WRaise "nonboolean-condition")``),
 ("m_if_fail", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !c a b env w. notret w ==> ev P s c env w ==> ev P s (TIf c a b) env w``),
 ("m_app_ret", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !f a env fv av w. ev P s f env (WRet fv) ==> ev P s a env (WRet av) ==>
   ap P s fv av w ==> ev P s (TApply f a) env w``),
 ("m_app_fail1", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !f a env w. notret w ==> ev P s f env w ==> ev P s (TApply f a) env w``),
("m_app_fail2",
  ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
    !f a env fv w. notret w ==> ev P s f env (WRet fv) ==>
      ev P s a env w ==> ev P s (TApply f a) env w``),
 ("m_thaw_ret",
  ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
    !e env v w. ev P s e env (WRet v) ==> th P s v w ==> ev P s (TThaw e) env w``),
 ("m_thaw_fail",
  ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
    !e env w. notret w ==> ev P s e env w ==> ev P s (TThaw e) env w``),
 ("ap_closure",
  ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
    !x e env a w. ev P s e ((x,a)::env) w ==> ap P s (RClosure x e env) a w``),
 ("ap_noncallable",
  ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
    !f a. (!x e env. f <> RClosure x e env) ==>
      (!g args. f <> RFunction g args) ==> (!e env. f <> RThunk e env) ==>
      ap P s f a (WRaise "not-callable")``),
 ("ap_thunk",
  ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
    !e env a. ap P s (RThunk e env) a (WRaise "arity")``),
 ("call_user",
  ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
    !f ps b args k. buriKLambdaEvaluatorGlobal$find_def f ds = SOME (ps,b) ==>
      call_named P (fname f) (MAP tr_rv args) k s =
      (if LENGTH args < LENGTH ps then
         MTau <|ctl := buriKLControl$Ret (tr_rv (RFunction f args)); kont := k; mem := s|>
       else MTau (continue_with P (DROP (LENGTH ps) (MAP tr_rv args)) k
         (buriKLControl$Eval (ZIP (MAP of_string ps,TAKE (LENGTH ps) (MAP tr_rv args)))
           (buriKLambdaEvaluatorRefinement$tr b)) s))``),
 ("ap_partial",
  ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
    !f args a ps b. buriKLambdaEvaluatorGlobal$find_def f ds = SOME (ps,b) ==>
      LENGTH (args ++ [a]) < LENGTH ps ==>
      ap P s (RFunction f args) a (WRet (RFunction f (args ++ [a])))``),
("ap_call", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !f args a ps b w. buriKLambdaEvaluatorGlobal$find_def f ds = SOME (ps,b) ==>
   LENGTH (args ++ [a]) = LENGTH ps ==>
   ev P s b (ZIP (ps,args ++ [a])) w ==>
   ap P s (RFunction f args) a w``),
 ("th_frozen", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !e env w. ev P s e env w ==> th P s (RThunk e env) w``),
 ("th_closure", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !x e env. th P s (RClosure x e env) (WRaise "arity")``),
 ("th_partial", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !f args ps b. buriKLambdaEvaluatorGlobal$find_def f ds = SOME (ps,b) ==>
   LENGTH args < LENGTH ps ==>
   th P s (RFunction f args) (WRet (RFunction f args))``),
("th_noncallable", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !f. (!x e env. f <> RClosure x e env) ==>
       (!g args. f <> RFunction g args) ==> (!e env. f <> RThunk e env) ==>
       buriKLambdaEvaluatorExtended$th P s f (WRaise "not-callable")``),
 ("m_global_found", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !x env ps b. buriKLambdaEvaluatorGlobal$find_def x ds = SOME (ps,b) ==> ps <> [] ==>
     buriKLambdaEvaluatorExtended$ev P s (TGlobal x) env (WRet (RFunction x []))``),
 ("m_global_missing", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !x env. buriKLambdaEvaluatorGlobal$find_def x ds = NONE ==>
     buriKLambdaEvaluatorExtended$ev P s (TGlobal x) env (WRaise "unbound-function")``),
 ("m_raise_str", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !e env t. buriKLambdaEvaluatorExtended$ev P s e env (WRet (RStr t)) ==>
     buriKLambdaEvaluatorExtended$ev P s (TRaise e) env (WRaise t)``),
 ("m_raise_nonstr", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !e env v. (!t. v <> RStr t) ==> buriKLambdaEvaluatorExtended$ev P s e env (WRet v) ==>
     buriKLambdaEvaluatorExtended$ev P s (TRaise e) env (WRaise "error-message-not-string")``),
 ("m_raise_fail", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !e env w. buriKLambdaEvaluatorExtended$notret w ==> buriKLambdaEvaluatorExtended$ev P s e env w ==>
     buriKLambdaEvaluatorExtended$ev P s (TRaise e) env w``),
 ("m_trap_ret", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !e h env v. buriKLambdaEvaluatorExtended$ev P s e env (WRet v) ==>
     buriKLambdaEvaluatorExtended$ev P s (TTrap e h) env (WRet v)``),
 ("m_trap_other", ``!P s ds. pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !e h env w. (w = WBudget \/ w = WUnsupported) ==> buriKLambdaEvaluatorExtended$ev P s e env w ==>
     buriKLambdaEvaluatorExtended$ev P s (TTrap e h) env w``),
("m_trap_raise_ret", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !e h env m hv w. buriKLambdaEvaluatorExtended$ev P s e env (WRaise m) ==>
   buriKLambdaEvaluatorExtended$ev P s h env (WRet hv) ==>
   buriKLambdaEvaluatorExtended$ap P s hv (RStr m) w ==>
   buriKLambdaEvaluatorExtended$ev P s (TTrap e h) env w``),
 ("m_trap_raise_fail", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !e h env m w. buriKLambdaEvaluatorExtended$notret w ==>
   buriKLambdaEvaluatorExtended$ev P s e env (WRaise m) ==>
   buriKLambdaEvaluatorExtended$ev P s h env w ==>
   buriKLambdaEvaluatorExtended$ev P s (TTrap e h) env w``),
 ("args_ret", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !e1 es env v vs. buriKLambdaEvaluatorExtended$ev P s e1 env (WRet v) ==>
   (case es of [] => vs = [] | _ => buriKLambdaEvaluatorExtended$argsr P s es env (AVals vs)) ==>
   buriKLambdaEvaluatorExtended$argsr P s (e1::es) env (AVals (v::vs))``),
 ("args_fail1", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !e1 es env w. buriKLambdaEvaluatorExtended$notret w ==>
   buriKLambdaEvaluatorExtended$ev P s e1 env w ==>
   buriKLambdaEvaluatorExtended$argsr P s (e1::es) env (AFail w)``),
 ("args_fail2", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !e1 e2 es env v w. buriKLambdaEvaluatorExtended$ev P s e1 env (WRet v) ==>
   buriKLambdaEvaluatorExtended$argsr P s (e2::es) env (AFail w) ==>
   buriKLambdaEvaluatorExtended$argsr P s (e1::e2::es) env (AFail w)``),
 ("m_prim_vals", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !op es env vs w. es <> [] ==> buriKLambdaEvaluatorExtended$argsr P s es env (AVals vs) ==>
   (!k. ?c. buriKLControl$call_named P (buriKLSyntax$of_string op)
      (MAP buriKLambdaEvaluatorRefinement$tr_rv vs) k s = MTau c /\ reaches2 P s c w k) ==>
   buriKLambdaEvaluatorExtended$ev P s (TPrim op es) env w``),
 ("m_prim_fail", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !op es env w. es <> [] ==> buriKLambdaEvaluatorExtended$argsr P s es env (AFail w) ==>
   buriKLambdaEvaluatorExtended$ev P s (TPrim op es) env w``),
 ("kl_prim2", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !op p vs k. MEM op ["+";"-";"*";"<";"cons";"hd";"tl";"cons?";"number?";"string?"] ==>
   buriKLambdaEvaluatorRefinement$prim_of op = SOME p ==> LENGTH vs = prim_arity p ==>
   ?c. buriKLControl$call_named P (buriKLSyntax$of_string op)
      (MAP buriKLambdaEvaluatorRefinement$tr_rv vs) k s = MTau c /\
      reaches2 P s c (buriKLambdaEvaluatorPrimitives$prim_spec op vs) k``),
("kl_prim_equal2", ``!P s ds. pure2 P ==> prims s ==> defs s ds ==>
   !a b k. ?c. buriKLControl$call_named P (of_string "=") (MAP tr_rv [a;b]) k s = MTau c /\
     reaches2 P s c (buriKLambdaEvaluatorPrimitives$eq_spec a b) k``),
 ("prim_spec_ok2", ``!ds. ds_ok ds ==> !op vs. EVERY (ok2 ds) vs ==>
   MEM op ["+";"-";"*";"<";"cons";"hd";"tl";"cons?";"number?";"string?"] ==>
   okv ds (buriKLambdaEvaluatorPrimitives$prim_spec op vs)``),
 ("defn_found", ``!ds. ds_ok ds ==> !f.
   (?ps b. buriKLambdaEvaluatorGlobal$find_def f ds = SOME (ps,b)) ==>
   !j v. buriKLambdaEvaluatorCapture$ask j "kl:buri.definition"
      [buriNative$Symbol f;buriKLambdaEvaluatorGlobal$enc_defs ds] = SOME v ==>
   ?ps b. buriKLambdaEvaluatorGlobal$find_def f ds = SOME (ps,b) /\
     v = buriKLambdaEvaluatorGlobal$enc_found (SOME (ps,b))``),
 ("step_all", ``!ds. ds_ok ds ==> !j.
   (!i. i <= j ==> buriKLambdaEvaluatorExtended$Seval ds i /\ buriKLambdaEvaluatorExtended$Sapply ds i /\ buriKLambdaEvaluatorExtended$Sargs ds i) ==>
   buriKLambdaEvaluatorExtended$Seval ds (SUC j) /\ buriKLambdaEvaluatorExtended$Sapply ds (SUC j) /\ buriKLambdaEvaluatorExtended$Sargs ds (SUC j)``),
 ("all_fuel", ``!ds. ds_ok ds ==> !n i. i <= n ==>
   buriKLambdaEvaluatorExtended$Seval ds i /\ buriKLambdaEvaluatorExtended$Sapply ds i /\ buriKLambdaEvaluatorExtended$Sargs ds i``),
 ("taus_run_wrong", ``!P c c' w. taus P c c' ==> buriKLControl$next P c' = MWrong w ==>
   ?m. krun P m c () = VWrong []``),
 ("klambda_refines_ext", ``!ds n e z r. ds_ok ds ==> sub2 e ==>
   buriNative$run n buriKLambdaEvaluatorCapture$program "kl:buri.eval"
    [buriKLambdaEvaluatorGlobal$enc_defs ds;enc_term e;enc_env [];buriNative$Integer z] =
      buriNative$Returned r ==>
   ?w. r = enc_verdict w /\ okv ds w /\
   !P s. pure2 P ==> prims s ==> defs s ds ==>
   (case w of
      WRet v => (?m. krun P m <|ctl := Eval [] (tr e); kont := []; mem := s|> () =
                       VDone [] (Normal (tr_rv v)))
    | WRaise msg => (?x m. exn2 msg x /\
         krun P m <|ctl := Eval [] (tr e); kont := []; mem := s|> () = VDone [] (Error x))
    | WUnsupported => (?m. krun P m <|ctl := Eval [] (tr e); kont := []; mem := s|> () = VWrong [])
    | WBudget => T)``),
 ("klambda_refines_ext_open", ``!ds k e env z r. ds_ok ds ==> sub2 e ==> okenv2 ds env ==>
   buriKLambdaEvaluatorCapture$ask k "kl:buri.eval"
     [buriKLambdaEvaluatorGlobal$enc_defs ds;enc_term e;enc_env env;buriNative$Integer z] = SOME r ==>
   ?w. r = enc_verdict w /\ okv ds w /\
   !P s kont. pure2 P ==> prims s ==> defs s ds ==>
   reaches2 P s <|ctl := Eval (tr_env env) (tr e); kont := kont; mem := s|> w kont``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso length (type_vars_in_term tm) = (if id = "lookup_app" then 1 else 0)
 then print ("BURI_GOAL KLambdaEvaluatorExtended.KLambdaEvaluatorExtended." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLambdaEvaluatorExtended.KLambdaEvaluatorExtended." goals;
val _ = export_theory();
