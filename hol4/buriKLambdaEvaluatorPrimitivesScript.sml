open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeHelpersTheory buriEqualityInductionOracleTheory
     buriEqualityInductionBaseInputTheory buriEqualityInductionKernelInputTheory
     buriKLambdaEvaluatorInputTheory buriNativeTheory buriKLambdaEvaluatorCaptureTheory;
val _ = new_theory "buriKLambdaEvaluatorPrimitives";
val _ = numLib.prefer_num();
Definition data_def:
 (data (RInt x) = T) /\
 (data (RBool b) = T) /\
 (data (RStr s) = T) /\
 (data (RSym s) = T) /\
 (data RNil = T) /\
 (data (RPair a d) = (data a /\ data d)) /\
 (data (RClosure x e env) = F) /\
 (data (RFunction f args) = F) /\
 (data (RThunk e env) = F)
End

Definition dom_def:
 dom = WRaise "primitive-domain-or-arity"
End

Definition prim_spec_def:
 prim_spec op vs =
   case (op,vs) of
     ("+",[RInt x;RInt y]) => WRet (RInt (x + y))
   | ("-",[RInt x;RInt y]) => WRet (RInt (x - y))
   | ("*",[RInt x;RInt y]) => WRet (RInt (x * y))
   | ("<",[RInt x;RInt y]) => WRet (RBool (x < y))
   | ("cons",[a;b]) => WRet (RPair a b)
   | ("hd",[RPair a _]) => WRet a
   | ("tl",[RPair _ b]) => WRet b
   | ("cons?",[RPair _ _]) => WRet (RBool T)
   | ("cons?",[_]) => WRet (RBool F)
   | ("number?",[RInt _]) => WRet (RBool T)
   | ("number?",[_]) => WRet (RBool F)
   | ("string?",[RStr _]) => WRet (RBool T)
   | ("string?",[_]) => WRet (RBool F)
   | _ => dom
End

Definition fnv_def:
 (fnv (RClosure _ _ _) = T) /\
 (fnv (RFunction _ _) = T) /\
 (fnv (RThunk _ _) = T) /\
 (fnv _ = F)
End

Definition eqv_def:
 (eqv (RPair a1 a2) (RPair b1 b2) =
    case eqv a1 b1 of SOME T => eqv a2 b2 | r => r) /\
 (eqv a b =
    if fnv a then (if fnv b then NONE else SOME F)
    else if fnv b then SOME F
    else SOME (buriNative$same (enc a) (enc b)))
End

Definition eqr_def:
 (eqr (SOME b) = Boolean b) /\
 (eqr NONE = Symbol "unsupported")
End

Definition eq_spec_def:
 eq_spec a b =
   case eqv a b of SOME x => WRet (RBool x) | NONE => WUnsupported
End

val goals = [
("ask_prim2",
  ``!k op a b r.
      MEM op ["+"; "-"; "*"; "<"; "cons"] ==>
      ask k "kl:buri.primitive" [Symbol op; L [enc a; enc b]] = SOME r ==>
      r = enc_verdict (prim_spec op [a; b])``),
 ("ask_prim1",
  ``!k op a r.
      MEM op ["hd"; "tl"; "cons?"; "number?"; "string?"] ==>
      ask k "kl:buri.primitive" [Symbol op; L [enc a]] = SOME r ==>
      r = enc_verdict (prim_spec op [a])``),
 ("ask_literal",
  ``!k a u.
      ask k "kl:buri.literal?" [enc a] = SOME u ==>
      u = Boolean F \/ data a``),
 ("ask_fnv",
  ``!k a u.
      ask k "kl:buri.function-value?" [enc a] = SOME u ==>
      u = Boolean (fnv a)``),
("ask_equal_leaf",
  ``!k x y A B r.
    ask k "kl:buri.equal-leaf" [Boolean x; Boolean y; A; B] = SOME r ==>
    r = (if x then (if y then Symbol "unsupported" else Boolean F)
         else if y then Boolean F else Boolean (buriNative$same A B))``),
 ("ask_equal_pair",
  ``!k u A B r.
    ask k "kl:buri.equal-pair" [u; A; B] = SOME r ==>
    (u = Boolean T /\ (?j. j < k /\ ask j "kl:buri.equal" [A; B] = SOME r)) \/
    (u <> Boolean T /\ r = u)``),
 ("ask_eq_verdict",
  ``!k opt r.
    ask k "kl:buri.equality-verdict" [eqr opt] = SOME r ==>
    r = enc_verdict (case opt of SOME x => WRet (RBool x) | NONE => WUnsupported)``),
 ("ask_equal_rv",
  ``!k a b u.
    ask k "kl:buri.equal" [enc a; enc b] = SOME u ==>
    u = eqr (eqv a b)``),
("ask_prim_equal", ``!k a b r.
   buriKLambdaEvaluatorCapture$ask k "kl:buri.primitive"
     [Symbol "="; L [enc a; enc b]] = SOME r ==>
   r = enc_verdict (eq_spec a b)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLambdaEvaluatorPrimitives.KLambdaEvaluatorPrimitives." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLambdaEvaluatorPrimitives.KLambdaEvaluatorPrimitives." goals;
val _ = export_theory();
