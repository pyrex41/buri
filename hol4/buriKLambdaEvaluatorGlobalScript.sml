open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeHelpersTheory buriEqualityInductionOracleTheory
     buriEqualityInductionBaseInputTheory buriEqualityInductionKernelInputTheory
     buriKLambdaEvaluatorInputTheory buriNativeTheory buriKLambdaEvaluatorCaptureTheory;
val _ = new_theory "buriKLambdaEvaluatorGlobal";
val _ = numLib.prefer_num();
val _ = type_abbrev ("defn", ``:(string # string list) # term``);

Definition enc_def_def:
 enc_def ((n,ps),b) = L [Symbol n; L (MAP Symbol ps); enc_term b]
End

Definition enc_defs_def:
 enc_defs ds = L (MAP enc_def ds)
End

Definition find_def_def:
 (find_def (x:string) ([]:defn list) = NONE) /\
 (find_def x (((n,ps),b)::ds) =
    if x = n then SOME (ps,b) else find_def x ds)
End

Definition enc_found_def:
 (enc_found (SOME (ps,b)) = L [Symbol "definition"; L (MAP Symbol ps); enc_term b]) /\
 (enc_found NONE = Symbol "missing")
End

Definition zipb_def:
 (zipb ([]:string list) ([]:rv list) = SOME []) /\
 (zipb [] (a::args) = NONE) /\
 (zipb (p::ps) [] = NONE) /\
 (zipb (p::ps) (a::args) = OPTION_MAP (CONS (p,a)) (zipb ps args))
End

Definition enc_zip_def:
 (enc_zip (SOME env) = L [Symbol "zipped"; enc_env env]) /\
 (enc_zip NONE = Symbol "mismatch")
End

Definition gate_value_def:
 gate_value (z:int) v = if z = 0 then enc_verdict WBudget else v
End

val goals = [
("ask_definition", ``!k x ds r.
   ask k "kl:buri.definition" [Symbol x; enc_defs ds] = SOME r ==>
   r = enc_found (find_def x ds)``),
 ("ask_append", ``!k xs ys r.
   ask k "kl:buri.append" [L (MAP enc xs); L (MAP enc ys)] = SOME r ==>
   r = L (MAP enc (xs ++ ys))``),
 ("ask_fewer", ``!k xs ys u.
   ask k "kl:buri.fewer?" [L xs; L ys] = SOME u ==>
   u = Boolean (LENGTH xs < LENGTH ys)``),
 ("zipb_combine", ``!ps args.
   LENGTH ps = LENGTH args ==> zipb ps args = SOME (ZIP (ps,args))``),
("ask_zip_h", ``!k X Y opt r.
   ask k "kl:buri.zip-h" [X; Y; enc_zip opt] = SOME r ==>
   r = (case opt of
          SOME env => L [Symbol "zipped"; Pair (L [X; Y]) (enc_env env)]
        | NONE => Symbol "mismatch")``),
 ("ask_zip", ``!k ps args r.
   ask k "kl:buri.zip" [L (MAP Symbol ps); L (MAP enc args)] = SOME r ==>
   r = enc_zip (zipb ps args)``),
 ("eval_global", ``!k D env z x r.
   ask (SUC k) "kl:buri.eval" [D; enc_term (TGlobal x); enc_env env; Integer z] = SOME r ==>
   (z = (0:int) /\ r = enc_verdict WBudget) \/
   (?v. ask k "kl:buri.definition" [Symbol x; D] = SOME v /\
        (!opt. v = enc_found opt ==>
               r = gate_value z (case opt of
                   NONE => enc_verdict (WRaise "unbound-function")
                 | SOME _ => enc_verdict (WRet (RFunction x [])))))``),
 ("eval_freeze", ``!k D env z e.
   ask (SUC k) "kl:buri.eval" [D; enc_term (TFreeze e); enc_env env; Integer z] =
   gate z (SOME (enc_verdict (WRet (RThunk e env))))``),
("eval_thaw", ``!k D env z e.
   ask (SUC k) "kl:buri.eval" [D; enc_term (TThaw e); enc_env env; Integer z] =
   gate z (case ask k "kl:buri.eval" [D; enc_term e; enc_env env; Integer (z - 1)] of
     SOME v => ask k "kl:buri.eval-thaw" [v; D; Integer (z - 1)]
   | NONE => NONE)``),
 ("thaw_verdict", ``!k D w N.
   ask (SUC k) "kl:buri.eval-thaw" [enc_verdict w; D; N] =
   case w of
     WRet (RThunk e env) => ask k "kl:buri.eval" [D; enc_term e; enc_env env; N]
   | WRet (RClosure _ _ _) => SOME (enc_verdict (WRaise "arity"))
   | WRet (RFunction f prev) =>
       (case ask k "kl:buri.definition" [Symbol f; D] of
          SOME dv => ask k "kl:buri.apply-global" [D; dv; Symbol f; L (MAP enc prev); N]
        | NONE => NONE)
   | WRet _ => SOME (enc_verdict (WRaise "not-callable"))
   | _ => SOME (enc_verdict w)``),
 ("apply_value_function", ``!k D f prev a z.
   ask (SUC k) "kl:buri.apply-value" [D; enc (RFunction f prev); enc a; Integer z] =
   gate z (case ask k "kl:buri.definition" [Symbol f; D] of
     SOME dv => (case ask k "kl:buri.append" [L (MAP enc prev); L [enc a]] of
        SOME args => ask k "kl:buri.apply-global" [D; dv; Symbol f; args; Integer z]
      | NONE => NONE)
   | NONE => NONE)``),
 ("apply_value_thunk", ``!k D e env a z.
   ask (SUC k) "kl:buri.apply-value" [D; enc (RThunk e env); enc a; Integer z] =
   gate z (SOME (enc_verdict (WRaise "arity")))``),
("apply_global_found", ``!k D ps b f args N r.
   ask (SUC k) "kl:buri.apply-global"
     [D; enc_found (SOME (ps,b)); Symbol f; L (MAP enc args); N] = SOME r ==>
   (((LENGTH args < LENGTH ps) = T) /\
     r = enc_verdict (WRet (RFunction f args))) \/
   (((LENGTH args < LENGTH ps) = F) /\
     (?zr. ask k "kl:buri.zip" [L (MAP Symbol ps); L (MAP enc args)] = SOME zr /\
           ask k "kl:buri.apply-bound" [D; enc_term b; zr; N] = SOME r))``),
 ("apply_global_missing", ``!k D f args N.
   ask (SUC k) "kl:buri.apply-global" [D; enc_found NONE; Symbol f; args; N] =
   SOME (enc_verdict (WRaise "unbound-function"))``),
 ("apply_bound_zipped", ``!k D b env (z:int).
   ask (SUC k) "kl:buri.apply-bound" [D; enc_term b; enc_zip (SOME env); Integer z] =
   ask k "kl:buri.eval" [D; enc_term b; enc_env env; Integer (z - 1)]``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLambdaEvaluatorGlobal.KLambdaEvaluatorGlobal." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLambdaEvaluatorGlobal.KLambdaEvaluatorGlobal." goals;
val _ = export_theory();
