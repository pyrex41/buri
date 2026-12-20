open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverEffectsTheory buriEffectContractTheory buriEffectBigStepTheory buriOrderCallInputTheory buriKernelListInputTheory buriOrderCallCorrectTheory buriNativeTheory;
val _ = new_theory "buriOrderCallPass";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["P"];
Definition link_def:
 link name =
   if name = "kl:occurrences" then "kl:buri.kernel.occurrences"
   else if name = "kl:reverse" then "kl:buri.kernel.reverse"
   else if name = "kl:not" then "kl:buri.kernel.not" else name
End

Definition linked_def:
 linked = buriOrderCallInput$order_call_program ++ buriKernelListInput$kernel_list_program
End

Definition P_def:
 P name = buriNative$lookup linked (link name)
End

Definition symbol_is_def:
 symbol_is s v = (case v of buriNative$Symbol t => s = t | _ => F)
End

Definition op_def:
 op (gen:computation) name args st =
   case (name,args) of
     ("kl:gensym",[buriNative$Symbol "arg"]) => gen st
   | ("kl:=",[buriNative$Symbol s;v]) => buriObserverEffects$Out (buriNative$Returned (buriNative$Boolean (symbol_is s v))) st []
   | ("kl:_scm.assert-boolean",[buriNative$Boolean b]) => buriObserverEffects$Out (buriNative$Returned (buriNative$Boolean b)) st []
   | _ => buriObserverEffects$Out (buriNative$external name args) st []
End

Definition returns_def:
 returns gen f vs v =
   (!st. buriEffectBigStep$evapp buriOrderCallPass$P (op gen) f vs st
           (buriObserverEffects$Out (buriNative$Returned v) st []))
End

Definition simple_def:
 simple x =
   case x of
     buriNative$Pair h t =>
       (symbol_is "quote" h /\ (case t of buriNative$Pair _ buriNative$Nil => T | _ => F)) \/
       (symbol_is "lambda" h /\ (case t of buriNative$Pair _ _ => T | _ => F))
   | _ => T
End

Definition has_comp_def:
 has_comp xs = EXISTS (\x. ~simple x) xs
End

Definition merge_spec_def:
 merge_spec b1 inner =
   let v = buriNative$L [buriNative$Symbol "let"; buriNative$L [b1]; inner] in
   case inner of
     buriNative$Pair h t =>
       if symbol_is "let*" h then
         (case t of buriNative$Pair bs (buriNative$Pair b buriNative$Nil) => buriNative$L [buriNative$Symbol "let*"; buriNative$Pair b1 bs; b]
                  | _ => v)
       else if symbol_is "let" h then
         (case t of buriNative$Pair (buriNative$Pair b2 buriNative$Nil) (buriNative$Pair b buriNative$Nil) => buriNative$L [buriNative$Symbol "let*"; buriNative$L [b1;b2]; b]
                  | _ => v)
       else v
   | _ => v
End

Definition guard_def:
 guard = buriNative$Call "eqv?" [buriNative$Lit (buriNative$Integer 0); buriNative$Call "kl:occurrences" [buriNative$Var "W5974"; buriNative$Var "V5973"]]
End

Definition fresh_body_def:
 fresh_body = buriNative$Let "W5974" (buriNative$Call "kl:gensym" [buriNative$Lit (buriNative$Symbol "arg")])
   (buriNative$If guard (buriNative$Var "W5974") (buriNative$Call "kl:_scm.fresh-call-variable" [buriNative$Var "V5973"]))
End

Definition keep_def:
 keep x xs = (simple x \/ ~has_comp xs)
End

Inductive Ord:
 (!r u. Ord [] r u (buriNative$L (REVERSE r))) /\
 (!x xs r u res. keep x xs = T /\ Ord xs (x::r) u res ==> Ord (x::xs) r u res) /\
 (!x xs r u name res. keep x xs = F /\ buriOrderCallCorrect$occurrences name u = 0 /\
    Ord xs (buriNative$Symbol name::r) (buriNative$Pair (buriNative$Symbol name) u) res ==>
    Ord (x::xs) r u (merge_spec (buriNative$L [buriNative$Symbol name;x]) res))
End

Definition shaped_def:
 shaped f res <=>
   (?args. res = buriNative$Pair (buriNative$Symbol f) args) \/
   (?bs b. res = buriNative$L [buriNative$Symbol "let*";bs;b]) \/
   (?b2 b. res = buriNative$L [buriNative$Symbol "let";buriNative$L [b2];b])
End

Definition bottom_def:
 bottom f r xs <=>
   (?r0. r = r0 ++ [buriNative$Symbol f]) \/ (r = [] /\ ?t. xs = buriNative$Symbol f::t)
End

Definition inputs_body_def:
 inputs_body =
 buriNative$If (buriNative$Call "null?" [buriNative$Var "V5977"]) (buriNative$Call "kl:reverse" [buriNative$Var "V5978"])
 (buriNative$If (buriNative$And (buriNative$Call "pair?" [buriNative$Var "V5977"])
   (buriNative$Or (buriNative$Call "kl:_scm.assert-boolean" [buriNative$Call "kl:_scm.simple-scheme-expression?" [buriNative$Call "car" [buriNative$Var "V5977"]]])
    (buriNative$Or (buriNative$Call "kl:not" [buriNative$Call "kl:_scm.has-computation?" [buriNative$Call "cdr" [buriNative$Var "V5977"]]]) (buriNative$Lit (buriNative$Boolean F)))))
  (buriNative$Let "_scm.arg5981" (buriNative$Call "cdr" [buriNative$Var "V5977"])
   (buriNative$Call "kl:_scm.order-call-inputs" [buriNative$Var "_scm.arg5981"; buriNative$Call "cons" [buriNative$Call "car" [buriNative$Var "V5977"]; buriNative$Var "V5978"]; buriNative$Var "V5979"]))
  (buriNative$If (buriNative$Call "pair?" [buriNative$Var "V5977"])
   (buriNative$Let "W5980" (buriNative$Call "kl:_scm.fresh-call-variable" [buriNative$Var "V5979"])
    (buriNative$Call "kl:_scm.merge-nested-lets"
     [buriNative$Call "cons" [buriNative$Lit (buriNative$Symbol "let");
       buriNative$Let "_scm.arg5984" (buriNative$Call "list" [buriNative$Call "list" [buriNative$Var "W5980"; buriNative$Call "car" [buriNative$Var "V5977"]]])
        (buriNative$Call "list" [buriNative$Var "_scm.arg5984";
          buriNative$Let "_scm.arg5982" (buriNative$Call "cdr" [buriNative$Var "V5977"])
           (buriNative$Let "_scm.arg5983" (buriNative$Call "cons" [buriNative$Var "W5980"; buriNative$Var "V5978"])
            (buriNative$Call "kl:_scm.order-call-inputs" [buriNative$Var "_scm.arg5982"; buriNative$Var "_scm.arg5983";
              buriNative$Call "cons" [buriNative$Var "W5980"; buriNative$Var "V5979"]]))])]]))
   (buriNative$Call "kl:shen.f-error" [buriNative$Lit (buriNative$Symbol "_scm.order-call-inputs")])))
End

val goals = [
("returns_def", ``!gen f vs d v.
    buriOrderCallPass$P f = SOME d ==> LENGTH (buriNative$params d) = LENGTH vs ==>
    buriEffectBigStep$yields buriOrderCallPass$P (buriOrderCallPass$op gen)
      (buriNative$arguments (buriNative$params d) vs) (buriNative$body d) v ==>
    returns gen f vs v``),
 ("returns_prim", ``!gen f vs v.
    buriOrderCallPass$P f = NONE ==>
    (!st. buriOrderCallPass$op gen f vs st = buriObserverEffects$Out (buriNative$Returned v) st []) ==>
    returns gen f vs v``),
 ("yields_call_returns", ``!gen rho f es vs v.
    LIST_REL (buriEffectBigStep$yields buriOrderCallPass$P (buriOrderCallPass$op gen) rho) es vs ==>
    returns gen f vs v ==>
    buriEffectBigStep$yields buriOrderCallPass$P (buriOrderCallPass$op gen) rho (buriNative$Call f es) v``),
 ("not_returns", ``!gen b. returns gen "kl:not" [buriNative$Boolean b] (buriNative$Boolean (~b))``),
("simple_returns", ``!gen x.
   returns gen "kl:_scm.simple-scheme-expression?" [x] (Boolean (simple x))``),
 ("has_comp_returns", ``!gen xs.
   returns gen "kl:_scm.has-computation?" [L xs] (Boolean (has_comp xs))``),
 ("occurrences_sample", ``!gen.
   buriEffectBigStep$evapp P (op gen) "kl:occurrences"
     [Symbol "a"; L [Symbol "b"; L [Symbol "a"]; Symbol "a"]] Nil
     (Out (Returned (Integer 2)) Nil [])``),
 ("occurrences_returns", ``!gen name v.
   returns gen "kl:occurrences" [Symbol name; v]
     (Integer (&(buriOrderCallCorrect$occurrences name v)))``),
 ("reverse_help_returns", ``!gen xs acc.
   returns gen "kl:buri.kernel.reverse-help" [L xs; L acc] (L (REVERSE xs ++ acc))``),
 ("reverse_returns", ``!gen r. returns gen "kl:reverse" [L r] (L (REVERSE r))``),
 ("merge_call", ``!gen b1 f args. ("let*" = f) = F ==> ("let" = f) = F ==>
   returns gen "kl:_scm.merge-nested-lets" [L [Symbol "let"; L [b1]; Pair (Symbol f) args]]
     (merge_spec b1 (Pair (Symbol f) args))``),
 ("merge_star", ``!gen b1 bs b.
   returns gen "kl:_scm.merge-nested-lets" [L [Symbol "let"; L [b1]; L [Symbol "let*"; bs; b]]]
     (merge_spec b1 (L [Symbol "let*"; bs; b]))``),
("merge_let", ``!gen b1 b2 b.
    returns gen "kl:_scm.merge-nested-lets"
      [L [Symbol "let"; L [b1]; L [Symbol "let"; L [b2]; b]]]
      (merge_spec b1 (L [Symbol "let"; L [b2]; b]))``),
 ("fresh_def", ``P "kl:_scm.fresh-call-variable" = SOME (Def ["V5973"] fresh_body)``),
 ("guard_symbol", ``!gen u name.
    buriEffectBigStep$yields P (op gen)
      (buriNative$bind (buriNative$arguments ["V5973"] [u]) "W5974" (Symbol name)) guard
      (Boolean ((0:int) = &(buriOrderCallCorrect$occurrences name u)))``),
 ("guard_other", ``!gen u w st. (!name. w <> Symbol name) ==>
    buriEffectBigStep$ev P (op gen)
      (buriNative$bind (buriNative$arguments ["V5973"] [u]) "W5974" w) guard st (Out Unsupported st [])``),
 ("answer_after", ``!c st es e $o.
    Out (Returned c) st es = buriEffectBigStep$after e $o ==>
    ?st' es'. $o = Out (Returned c) st' es'``),
 ("fresh_fixed", ``!gen n u st c st' es.
    buriEffectContract$apply n P (op gen) "kl:_scm.fresh-call-variable" [u] st = Out (Returned c) st' es ==>
    ?name. c = Symbol name /\ buriOrderCallCorrect$occurrences name u = 0``),
 ("fresh_success", ``!gen u st c st' es.
    buriEffectBigStep$evapp P (op gen) "kl:_scm.fresh-call-variable" [u] st (Out (Returned c) st' es) ==>
    ?name. c = Symbol name /\ buriOrderCallCorrect$occurrences name u = 0``),
 ("inputs_def", ``P "kl:_scm.order-call-inputs" = SOME (Def ["V5977"; "V5978"; "V5979"] inputs_body)``),
("merge_shaped", ``!gen f b1 inner. "let*" <> f ==> "let" <> f ==>
   shaped f inner ==>
   returns gen "kl:_scm.merge-nested-lets" [L [Symbol "let"; L [b1]; inner]] (merge_spec b1 inner) /\
   shaped f (merge_spec b1 inner)``),
 ("returned_not_stopped", ``!c st es.
   buriEffectBigStep$stops (Out (Returned c) st es) ==> F``),
 ("after_returned", ``!e out c st es.
   buriEffectBigStep$after e out = Out (Returned c) st es ==>
   buriEffectBigStep$stops out ==> F``),
 ("inputs_success", ``!gen f. "let*" <> f ==> "let" <> f ==>
   !xs r u st c st' es. bottom f r xs ==>
   buriEffectBigStep$evapp P (buriOrderCallPass$op gen) "kl:_scm.order-call-inputs"
     [L xs; L r; u] st (Out (Returned c) st' es) ==>
   Ord xs r u c /\ shaped f c``),
 ("order_call_success", ``!gen f args st c st' es.
   "let*" <> f ==> "let" <> f ==>
   buriEffectBigStep$evapp P (buriOrderCallPass$op gen) "kl:_scm.order-call"
     [L (Symbol f::args)] st (Out (Returned c) st' es) ==>
   Ord (Symbol f::args) [] (L (Symbol f::args)) c /\ shaped f c``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL OrderCallPass.OrderCallPass." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "OrderCallPass.OrderCallPass." goals;
val _ = export_theory();
