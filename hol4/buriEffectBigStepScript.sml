open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeTheory buriObserverEffectsTheory buriEffectContractTheory buriCallRefinementTheory;
val _ = new_theory "buriEffectBigStep";
val _ = numLib.prefer_num();
Definition monotone_def:
 monotone (f:num -> computation) =
   (!n m. n <= m ==> buriEffectContract$approximates (f n) (f m))
End

Definition conv_def:
 conv (f:num -> computation) st out =
   (buriEffectContract$completed out /\ ?n. f n st = out)
End

Definition stops_def:
 stops res = (!v. buriObserverEffects$answer res <> buriNative$Returned v)
End

Definition after_def:
 after es res =
   buriObserverEffects$Out (buriObserverEffects$answer res)
     (buriObserverEffects$records res) (es ++ buriObserverEffects$trace res)
End

Definition ev_def:
 ev p operation rho e st out <=>
   conv (\n. buriObserverEffects$eval_with n p operation rho e) st out
End

Definition evs_def:
 evs p operation rho es kont st out <=>
   conv (\n. buriEffectContract$many n p operation rho es (kont n)) st out
End

Definition evapp_def:
 evapp p operation f vs st out <=>
   conv (\n. buriEffectContract$apply n p operation f vs) st out
End

Definition yields_def:
 yields p operation rho e v <=>
   !st. ev p operation rho e st (buriObserverEffects$Out (buriNative$Returned v) st [])
End

val goals = [
("after_nil", ``!out. after [] out = out``),
 ("after_app", ``!a b out. after a (after b out) = after (a ++ b) out``),
 ("returned_completed", ``!v s es.
   buriEffectContract$completed (buriObserverEffects$Out (buriNative$Returned v) s es)``),
 ("conv_det", ``!f st a b. monotone f ==> conv f st a ==> conv f st b ==> a = b``),
("conv_fixed", ``!f n st res out.
   monotone f ==> f n st = res ==> buriEffectContract$completed res ==>
   conv f st out ==> res = out``),
 ("conv_shift", ``!f st out.
   monotone f ==> (conv (λn. f (SUC n)) st out <=> conv f st out)``),
 ("conv_ext", ``!f g st out.
   (!n st0. f n st0 = g n st0) ==> (conv f st out <=> conv g st out)``),
 ("conv_bind", ``!f g st out.
   monotone f ==> (!v. monotone (λn. g n v)) ==>
   (conv (λn. buriObserverEffects$bind (f n) (g n)) st out <=>
     (?v s1 e1 o2.
       conv f st (buriObserverEffects$Out (buriNative$Returned v) s1 e1) /\
       conv (λn. g n v) s1 o2 /\ out = after e1 o2) \/
     (conv f st out /\ stops out))``),
("eval_monotone", ``!p op rho e.
    monotone (λn. buriObserverEffects$eval_with n p op rho e)``),
 ("apply_monotone", ``!p op f vs.
    monotone (λn. buriEffectContract$apply n p op f vs)``),
 ("many_monotone", ``!p op rho es kont.
    (!vs. monotone (λn. kont n vs)) ==>
    monotone (λn. buriEffectContract$many n p op rho es (kont n))``),
 ("const_monotone", ``!c. monotone (λn. c)``),
("bind_inv", ``!m k st out.
   buriObserverEffects$bind m k st = out ==> buriEffectContract$completed out ==>
   (?v s1 e1. m st = buriObserverEffects$Out (buriNative$Returned v) s1 e1 /\
      buriEffectContract$completed (k v s1) /\ out = after e1 (k v s1)) \/
   (m st = out /\ stops out)``),
 ("ev_det", ``!p op rho e st a b.
   ev p op rho e st a ==> ev p op rho e st b ==> a = b``),
 ("evapp_det", ``!p op f vs st a b.
   evapp p op f vs st a ==> evapp p op f vs st b ==> a = b``),
 ("ev_completed", ``!p op rho e st out.
   ev p op rho e st out ==> buriEffectContract$completed out``),
("ev_lit", ``!p op rho v st out.
   ev p op rho (buriNative$Lit v) st out <=>
   out = buriObserverEffects$Out (buriNative$Returned v) st []``),
 ("ev_var", ``!p op rho s v st out. rho s = SOME v ==>
   (ev p op rho (buriNative$Var s) st out <=>
    out = buriObserverEffects$Out (buriNative$Returned v) st [])``),
 ("ev_let", ``!p op rho s a b st out.
   ev p op rho (buriNative$Let s a b) st out <=>
   ((?v s1 e1 o2.
       ev p op rho a st (buriObserverEffects$Out (buriNative$Returned v) s1 e1) /\
       ev p op (buriNative$bind rho s v) b s1 o2 /\ out = after e1 o2) \/
    (ev p op rho a st out /\ stops out))``),
 ("ev_if", ``!p op rho c a b st out.
   ev p op rho (buriNative$If c a b) st out <=>
   ((?v s1 e1 o2.
       ev p op rho c st (buriObserverEffects$Out (buriNative$Returned v) s1 e1) /\
       ev p op rho (case v of buriNative$Boolean F => b | _ => a) s1 o2 /\
       out = after e1 o2) \/
    (ev p op rho c st out /\ stops out))``),
("ev_call", ``!p op rho f es st out.
   ev p op rho (Call f es) st out <=>
   evs p op rho es (\n. buriEffectContract$apply n p op f) st out``),
 ("evs_nil", ``!p op rho kont st out.
   evs p op rho [] kont st out <=> conv (\n. kont n []) st out``),
 ("evs_cons", ``!p op rho a es kont st out.
   (!vs. monotone (\n. kont n vs)) ==>
   (evs p op rho (a::es) kont st out <=>
    (?v s1 e1 o2. ev p op rho a st (Out (Returned v) s1 e1) /\
      evs p op rho es (\n vs. kont n (v::vs)) s1 o2 /\ out = after e1 o2) \/
    (ev p op rho a st out /\ stops out))``),
 ("evapp_def", ``!p op f vs d st out.
   p f = SOME d ==> LENGTH (params d) = LENGTH vs ==>
   (evapp p op f vs st out <=> ev p op (arguments (params d) vs) (body d) st out)``),
 ("evapp_op", ``!p op f vs st out.
   p f = NONE ==>
   (evapp p op f vs st out <=> buriEffectContract$completed out /\ op f vs st = out)``),
 ("yields_ev", ``!p op rho e v st out.
   yields p op rho e v ==> ev p op rho e st out ==> out = Out (Returned v) st []``),
 ("yields_at", ``!p op n rho e v st out.
   yields p op rho e v ==> buriObserverEffects$eval_with n p op rho e st = out ==>
   buriEffectContract$completed out ==> out = Out (Returned v) st []``),
 ("evs_yields", ``!p op rho es vs.
   LIST_REL (yields p op rho) es vs ==>
   !kont. (!vs. monotone (\n. kont n vs)) ==>
   !st out. evs p op rho es kont st out <=> conv (\n. kont n vs) st out``),
("ev_call_yields",
  ``!p op rho f es vs st out.
    LIST_REL (yields p op rho) es vs ==>
    (ev p op rho (buriNative$Call f es) st out <=> evapp p op f vs st out)``),
 ("yields_lit",
  ``!p op rho v. yields p op rho (buriNative$Lit v) v``),
 ("yields_var",
  ``!p op rho s v. rho s = SOME v ==> yields p op rho (buriNative$Var s) v``),
 ("yields_prim",
  ``!p op rho f es vs v.
    LIST_REL (yields p op rho) es vs ==> p f = NONE ==>
    (!st. op f vs st = buriObserverEffects$Out (buriNative$Returned v) st []) ==>
    yields p op rho (buriNative$Call f es) v``),
("yields_def", ``!p op rho f es vs d v.
   LIST_REL (yields p op rho) es vs ==> p f = SOME d ==>
   LENGTH (buriNative$params d) = LENGTH vs ==>
   yields p op (buriNative$arguments (buriNative$params d) vs) (buriNative$body d) v ==>
   yields p op rho (buriNative$Call f es) v``),
 ("yields_if", ``!p op rho c a b cv v. yields p op rho c cv ==>
   yields p op rho (case cv of Boolean F => b | _ => a) v ==>
   yields p op rho (buriNative$If c a b) v``),
 ("yields_let", ``!p op rho s a b av v. yields p op rho a av ==>
   yields p op (buriNative$bind rho s av) b v ==>
   yields p op rho (buriNative$Let s a b) v``),
 ("ev_and", ``!p op rho a b st out. ev p op rho (buriNative$And a b) st out <=>
   (?v s1 e1 o2. ev p op rho a st (buriObserverEffects$Out (buriNative$Returned v) s1 e1) /\
     conv (\n. case v of Boolean F => buriObserverEffects$ret v
                       | _ => buriObserverEffects$eval_with n p op rho b) s1 o2 /\
     out = after e1 o2) \/
   (ev p op rho a st out /\ stops out)``),
("ev_or", ``!p op rho a b st out.
   ev p op rho (buriNative$Or a b) st out <=>
   ((?v s1 e1 o2.
       ev p op rho a st (buriObserverEffects$Out (buriNative$Returned v) s1 e1) /\
       conv (\n. case v of
                    buriNative$Boolean F => buriObserverEffects$eval_with n p op rho b
                  | _ => buriObserverEffects$ret v) s1 o2 /\
       out = after e1 o2) \/
    (ev p op rho a st out /\ stops out))``),
 ("conv_ret", ``!v st out.
   conv (\n. buriObserverEffects$ret v) st out <=>
   out = buriObserverEffects$Out (buriNative$Returned v) st []``),
 ("yields_and_false", ``!p op rho a b.
   yields p op rho a (buriNative$Boolean F) ==>
   yields p op rho (buriNative$And a b) (buriNative$Boolean F)``),
 ("yields_and_true", ``!p op rho a b av v.
   yields p op rho a av ==> av <> buriNative$Boolean F ==>
   yields p op rho b v ==> yields p op rho (buriNative$And a b) v``),
("yields_or_false", ``!p op rho a b v.
   yields p op rho a (Boolean F) ==> yields p op rho b v ==>
   yields p op rho (Or a b) v``),
 ("yields_or_true", ``!p op rho a b av.
   yields p op rho a av ==> av <> Boolean F ==>
   yields p op rho (Or a b) av``),
 ("yields_and", ``!p op rho a b av v.
   yields p op rho a av ==>
   yields p op rho (case av of Boolean F => Lit (Boolean F) | _ => b) v ==>
   yields p op rho (And a b) v``),
 ("yields_or", ``!p op rho a b av v.
   yields p op rho a av ==>
   yields p op rho (case av of Boolean F => b | _ => Lit av) v ==>
   yields p op rho (Or a b) v``),
("yields_returns", ``!p op rho f es vs v.
   LIST_REL (yields p op rho) es vs ==>
   (!st. evapp p op f vs st (buriObserverEffects$Out (buriNative$Returned v) st [])) ==>
   yields p op rho (buriNative$Call f es) v``),
 ("ev_if_yields", ``!p op rho c a b cv st out.
   yields p op rho c cv ==>
   (ev p op rho (buriNative$If c a b) st out <=>
    ev p op rho (case cv of buriNative$Boolean F => b | _ => a) st out)``),
 ("ev_let_yields", ``!p op rho s a b av st out.
   yields p op rho a av ==>
   (ev p op rho (buriNative$Let s a b) st out <=>
    ev p op (buriNative$bind rho s av) b st out)``),
 ("evs_prefix", ``!p op rho pre vpre.
   LIST_REL (yields p op rho) pre vpre ==>
   !rest kont. (!vs. monotone (\n. kont n vs)) ==>
   !st out. evs p op rho (pre ++ rest) kont st out <=>
            evs p op rho rest (\n vs. kont n (vpre ++ vs)) st out``),
 ("evs_congruent", ``!p op rho sigma es kont st out.
   (!e. MEM e es ==> !n st0.
     buriObserverEffects$eval_with n p op rho e st0 =
     buriObserverEffects$eval_with n p op sigma e st0) ==>
   (evs p op rho es kont st out <=> evs p op sigma es kont st out)``),
 ("ev_let_congr", ``!p op rho s a b b' st out.
   (!x st0 out0. ev p op (buriNative$bind rho s x) b st0 out0 <=>
                  ev p op (buriNative$bind rho s x) b' st0 out0) ==>
   (ev p op rho (buriNative$Let s a b) st out <=>
    ev p op rho (buriNative$Let s a b') st out)``),
 ("ev_call_focus", ``!p op rho f pre a post vpre vpost st out.
   LIST_REL (yields p op rho) pre vpre ==>
   LIST_REL (yields p op rho) post vpost ==>
   (ev p op rho (buriNative$Call f (pre ++ (a::post))) st out <=>
    (?v s1 e1 o2. ev p op rho a st (buriObserverEffects$Out (buriNative$Returned v) s1 e1) /\
                   evapp p op f (vpre ++ (v::vpost)) s1 o2 /\ out = after e1 o2) \/
    (ev p op rho a st out /\ stops out))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EffectBigStep.EffectBigStep." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EffectBigStep.EffectBigStep." goals;
val _ = export_theory();
