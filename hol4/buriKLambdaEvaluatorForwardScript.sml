open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeHelpersTheory buriEqualityInductionOracleTheory
     buriEqualityInductionBaseInputTheory buriEqualityInductionKernelInputTheory
     buriKLambdaEvaluatorInputTheory buriNativeTheory buriKLambdaEvaluatorCaptureTheory
     buriKLambdaEvaluatorGlobalTheory buriKLambdaEvaluatorPrimitivesTheory;
val _ = new_theory "buriKLambdaEvaluatorForward";
val _ = numLib.prefer_num();

Definition eq_bound_def:
 (eq_bound (RPair a b) = 3 + eq_bound a + eq_bound b) /\
 (eq_bound _ = 3)
End

val goals = [
("ask_mono", ``!j k s vs v.
   j <= k ==> ask j s vs = SOME v ==> ask k s vs = SOME v``),
 ("fwd_equal", ``!k a b.
   ask (SUC k) "kl:=" [a; b] = SOME (Boolean (same a b))``),
 ("fwd_assert", ``!k b.
   ask (SUC k) "kl:_scm.assert-boolean" [Boolean b] = SOME (Boolean b)``),
 ("fwd_get", ``!rho x k.
   SUC (LENGTH rho) <= k ==>
   ask (SUC k) "kl:buri.get" [Symbol x; enc_env rho] =
   SOME (case assoc x rho of
           SOME v => L [Symbol "found"; enc v]
         | NONE => Symbol "missing")``),
("fwd_definition", ``!ds x k. SUC (LENGTH ds) <= k ==>
   ask (SUC k) "kl:buri.definition" [Symbol x; enc_defs ds] =
   SOME (enc_found (find_def x ds))``),
 ("fwd_append", ``!xs ys k. SUC (LENGTH xs) <= k ==>
   ask (SUC k) "kl:buri.append" [L (MAP enc xs); L (MAP enc ys)] =
   SOME (L (MAP enc (xs ++ ys)))``),
 ("fwd_fewer", ``!xs ys k. SUC (LENGTH xs) <= k ==>
   ask (SUC k) "kl:buri.fewer?" [L xs; L ys] =
   SOME (Boolean (LENGTH xs < LENGTH ys))``),
 ("fwd_zip_h", ``!k X Y opt.
   ask (SUC k) "kl:buri.zip-h" [X; Y; enc_zip opt] =
   SOME (case opt of
           SOME env => L [Symbol "zipped"; Pair (L [X; Y]) (enc_env env)]
         | NONE => Symbol "mismatch")``),
("fwd_zip", ``!ps args k. SUC (LENGTH ps) <= k ==>
   ask (SUC k) "kl:buri.zip" [L (MAP Symbol ps); L (MAP enc args)] =
   SOME (enc_zip (zipb ps args))``),
 ("fwd_fnv", ``!k a.
   ask (SUC k) "kl:buri.function-value?" [enc a] = SOME (Boolean (fnv a))``),
 ("fwd_equal_leaf", ``!k x y A B.
   ask (SUC (SUC k)) "kl:buri.equal-leaf" [Boolean x; Boolean y; A; B] =
   SOME (if x then (if y then Symbol "unsupported" else Boolean F)
         else if y then Boolean F else Boolean (same A B))``),
 ("fwd_equal_pair", ``!k u A B.
   ask (SUC (SUC k)) "kl:buri.equal-pair" [u; A; B] =
   case u of Boolean T => ask (SUC k) "kl:buri.equal" [A; B]
           | _ => SOME u``),
("fwd_equal_rv", ``!a b k. eq_bound a <= k ==>
    ask k "kl:buri.equal" [enc a; enc b] = SOME (eqr (eqv a b))``),
 ("fwd_eq_verdict", ``!k opt.
    ask (SUC k) "kl:buri.equality-verdict" [eqr opt] =
    SOME (enc_verdict (case opt of SOME x => WRet (RBool x) | NONE => WUnsupported))``),
 ("fwd_prim_equal", ``!a b k. SUC (eq_bound a) <= k ==>
    ask (SUC k) "kl:buri.primitive" [Symbol "="; L [enc a; enc b]] =
    SOME (enc_verdict (eq_spec a b))``),
 ("fwd_prim2", ``!k op a b. MEM op ["+"; "-"; "*"; "<"; "cons"] ==>
    ask (SUC k) "kl:buri.primitive" [Symbol op; L [enc a; enc b]] =
    SOME (enc_verdict (prim_spec op [a; b]))``),
("fwd_prim1", ``!k op a.
   MEM op ["hd"; "tl"; "cons?"; "number?"; "string?"] ==>
   ask (SUC k) "kl:buri.primitive" [Symbol op; L [enc a]] =
   SOME (enc_verdict (prim_spec op [a]))``),
 ("fwd_if", ``!k w D a b Env N.
   ask (SUC (SUC k)) "kl:buri.eval-if" [enc_verdict w; D; a; b; Env; N] =
   (case w of
      WRet (RBool T) => ask (SUC k) "kl:buri.eval" [D; a; Env; N]
    | WRet (RBool F) => ask (SUC k) "kl:buri.eval" [D; b; Env; N]
    | WRet _ => SOME (enc_verdict (WRaise "nonboolean-condition"))
    | _ => SOME (enc_verdict w))``),
 ("fwd_eval_global", ``!k D env z x opt.
   ask k "kl:buri.definition" [Symbol x; D] = SOME (enc_found opt) ==>
   ask (SUC k) "kl:buri.eval" [D; enc_term (TGlobal x); enc_env env; Integer z] =
   SOME (gate_value z (case opt of
      NONE => enc_verdict (WRaise "unbound-function")
    | SOME _ => enc_verdict (WRet (RFunction x []))))``),
 ("fwd_apply_global", ``!k D ps b f args N.
   SUC (SUC (LENGTH args)) <= k ==>
   ask (SUC k) "kl:buri.apply-global"
     [D; enc_found (SOME (ps,b)); Symbol f; L (MAP enc args); N] =
   (if LENGTH args < LENGTH ps then SOME (enc_verdict (WRet (RFunction f args)))
    else case ask k "kl:buri.zip" [L (MAP Symbol ps); L (MAP enc args)] of
       SOME zr => ask k "kl:buri.apply-bound" [D; enc_term b; zr; N]
     | NONE => NONE)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLambdaEvaluatorForward.KLambdaEvaluatorForward." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLambdaEvaluatorForward.KLambdaEvaluatorForward." goals;
val _ = export_theory();
