open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeHelpersTheory buriEqualityInductionOracleTheory
     buriEqualityInductionBaseInputTheory buriEqualityInductionKernelInputTheory
     buriKLambdaEvaluatorInputTheory buriNativeTheory buriKLambdaEvaluatorCaptureTheory;
val _ = new_theory "buriKLambdaEvaluatorEquations";
val _ = numLib.prefer_num();

val goals = [
("eval_lit", ``!k D env (z:int) d.
   ask (SUC k) "kl:buri.eval" [D; enc_term (TLit d); enc_env env; Integer z] =
   gate z (SOME (enc_verdict (WRet d)))``),
 ("eval_var", ``!k D env (z:int) x.
   ask (SUC k) "kl:buri.eval" [D; enc_term (TVar x); enc_env env; Integer z] =
   gate z (case ask k "kl:buri.get" [Symbol x; enc_env env] of
             SOME v => ask k "kl:buri.lookup-value" [v]
           | NONE => NONE)``),
 ("eval_lambda", ``!k D env (z:int) x b.
   ask (SUC k) "kl:buri.eval" [D; enc_term (TLambda x b); enc_env env; Integer z] =
   gate z (SOME (enc_verdict (WRet (RClosure x b env))))``),
 ("eval_apply", ``!k D env (z:int) f a.
   ask (SUC k) "kl:buri.eval" [D; enc_term (TApply f a); enc_env env; Integer z] =
   gate z (case ask k "kl:buri.eval" [D; enc_term f; enc_env env; Integer (z - 1)] of
             SOME v => ask k "kl:buri.eval-function" [v; D; enc_term a; enc_env env; Integer (z - 1)]
           | NONE => NONE)``),
("eval_let", ``!k D env z x a b. ask (SUC k) "kl:buri.eval" [D; enc_term (TLet x a b); enc_env env; Integer z] =
 gate z (case ask k "kl:buri.eval" [D; enc_term a; enc_env env; Integer (z - 1)] of
     SOME v => ask k "kl:buri.eval-let" [v; D; Symbol x; enc_term b; enc_env env; Integer (z - 1)] | NONE => NONE)``),
 ("eval_if", ``!k D env z c a b. ask (SUC k) "kl:buri.eval" [D; enc_term (TIf c a b); enc_env env; Integer z] =
 gate z (case ask k "kl:buri.eval" [D; enc_term c; enc_env env; Integer (z - 1)] of
     SOME v => ask k "kl:buri.eval-if" [v; D; enc_term a; enc_term b; enc_env env; Integer (z - 1)] | NONE => NONE)``),
 ("eval_prim", ``!k D env z op args. ask (SUC k) "kl:buri.eval" [D; enc_term (TPrim op args); enc_env env; Integer z] =
 gate z (case ask k "kl:buri.eval-args" [D; L (MAP enc_term args); enc_env env; Integer (z - 1)] of
     SOME v => ask k "kl:buri.eval-primitive" [v; Symbol op] | NONE => NONE)``),
 ("eval_raise", ``!k D env z e. ask (SUC k) "kl:buri.eval" [D; enc_term (TRaise e); enc_env env; Integer z] =
 gate z (case ask k "kl:buri.eval" [D; enc_term e; enc_env env; Integer (z - 1)] of
     SOME v => ask k "kl:buri.eval-raise" [v] | NONE => NONE)``),
("eval_trap", ``!k D env z e h.
   ask (SUC k) "kl:buri.eval" [D; enc_term (TTrap e h); enc_env env; Integer z] =
   gate z (case ask k "kl:buri.eval" [D; enc_term e; enc_env env; Integer (z - 1)] of
     SOME v => ask k "kl:buri.eval-trap" [v; D; enc_term h; enc_env env; Integer (z - 1)]
   | NONE => NONE)``),
 ("lookup_found", ``!k v.
   ask (SUC k) "kl:buri.lookup-value" [L [Symbol "found"; enc v]] =
   SOME (enc_verdict (WRet v))``),
 ("lookup_missing", ``!k.
   ask (SUC k) "kl:buri.lookup-value" [Symbol "missing"] =
   SOME (enc_verdict (WRaise "unbound-variable"))``),
 ("let_verdict", ``!k D w x b env N.
   ask (SUC k) "kl:buri.eval-let" [enc_verdict w; D; Symbol x; b; enc_env env; N] =
   case w of WRet v => ask k "kl:buri.eval" [D; b; enc_env ((x,v)::env); N]
           | _ => SOME (enc_verdict w)``),
("if_verdict", ``!k D w a b Env N r.
   ask (SUC k) "kl:buri.eval-if" [enc_verdict w; D; a; b; Env; N] = SOME r ==>
   (case w of
      WRet (RBool T) => ask k "kl:buri.eval" [D; a; Env; N] = SOME r
    | WRet (RBool F) => ask k "kl:buri.eval" [D; b; Env; N] = SOME r
    | WRet _ => r = enc_verdict (WRaise "nonboolean-condition")
    | _ => r = enc_verdict w)``),
 ("function_verdict", ``!k D w a Env N.
   ask (SUC k) "kl:buri.eval-function" [enc_verdict w; D; a; Env; N] =
   (case w of
      WRet f => (case ask k "kl:buri.eval" [D; a; Env; N] of
                   SOME v => ask k "kl:buri.eval-argument" [v; D; enc f; N]
                 | NONE => NONE)
    | _ => SOME (enc_verdict w))``),
 ("argument_verdict", ``!k D w Fv N.
   ask (SUC k) "kl:buri.eval-argument" [enc_verdict w; D; Fv; N] =
   (case w of
      WRet a => ask k "kl:buri.apply-value" [D; Fv; enc a; N]
    | _ => SOME (enc_verdict w))``),
 ("apply_value_eq", ``!k D f a (z:int).
   (!g args. f <> RFunction g args) ==>
   (!e env. f <> RThunk e env) ==>
   ask (SUC k) "kl:buri.apply-value" [D; enc f; enc a; Integer z] =
   gate z (case f of
      RClosure x e env => ask k "kl:buri.eval"
        [D; enc_term e; enc_env ((x,a)::env); Integer (z - 1)]
    | _ => SOME (enc_verdict (WRaise "not-callable")))``),
("args_nil",
  ``!k D Env N.
      ask (SUC k) "kl:buri.eval-args" [D; L (MAP enc_term []); Env; N] =
      SOME (enc_args (AVals []))``),
 ("args_cons",
  ``!k D e es Env N.
      ask (SUC k) "kl:buri.eval-args" [D; L (MAP enc_term (e::es)); Env; N] =
      (case ask k "kl:buri.eval" [D; enc_term e; Env; N] of
         SOME v => ask k "kl:buri.eval-args-first" [v; D; L (MAP enc_term es); Env; N]
       | NONE => NONE)``),
 ("args_first",
  ``!k D w Es Env N.
      ask (SUC k) "kl:buri.eval-args-first" [enc_verdict w; D; Es; Env; N] =
      (case w of
         WRet v => (case ask k "kl:buri.eval-args" [D; Es; Env; N] of
                      SOME r => ask k "kl:buri.eval-args-rest" [enc v; r]
                    | NONE => NONE)
       | _ => SOME (enc_verdict w))``),
 ("args_rest",
  ``!k v a.
      ask (SUC k) "kl:buri.eval-args-rest" [enc v; enc_args a] =
      SOME (enc_args (case a of AVals vs => AVals (v::vs) | AFail w => AFail w))``),
("primitive_args",
  ``!k a op.
    ask (SUC k) "kl:buri.eval-primitive" [enc_args a; Symbol op] =
    (case a of
       AVals vs => ask k "kl:buri.primitive" [Symbol op; L (MAP enc vs)]
     | AFail w => SOME (enc_verdict w))``),
 ("raise_verdict",
  ``!k w.
    ask (SUC k) "kl:buri.eval-raise" [enc_verdict w] =
    (case w of
       WRet (RStr s) => SOME (enc_verdict (WRaise s))
     | WRet _ => SOME (enc_verdict (WRaise "error-message-not-string"))
     | _ => SOME (enc_verdict w))``),
 ("trap_verdict",
  ``!k D w H Env N.
    ask (SUC k) "kl:buri.eval-trap" [enc_verdict w; D; H; Env; N] =
    (case w of
       WRaise m =>
         (case ask k "kl:buri.eval" [D; H; Env; N] of
            SOME v => ask k "kl:buri.eval-handler" [v; D; Text m; N]
          | NONE => NONE)
     | _ => SOME (enc_verdict w))``),
 ("handler_verdict",
  ``!k D w m N.
    ask (SUC k) "kl:buri.eval-handler" [enc_verdict w; D; Text m; N] =
    (case w of
       WRet h => ask k "kl:buri.apply-value" [D; enc h; enc (RStr m); N]
     | _ => SOME (enc_verdict w))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLambdaEvaluatorEquations.KLambdaEvaluatorEquations." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLambdaEvaluatorEquations.KLambdaEvaluatorEquations." goals;
val _ = export_theory();
