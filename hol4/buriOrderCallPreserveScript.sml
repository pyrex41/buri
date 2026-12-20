open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverEffectsTheory buriEffectContractTheory buriEffectBigStepTheory buriDecodeFactsTheory buriOrderCallCorrectTheory buriOrderCallPassTheory buriNativeTheory;
val _ = new_theory "buriOrderCallPreserve";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["vars","atom_syntax","bound_args","never_completes","no_lambda","covers","prefix_ok","target_shape"];
Definition vars_def:
 vars es = FLAT (MAP buriEffectContract$variables es)
End
Definition atom_syntax_def:
 atom_syntax e =
   (case e of buriNative$Lit v => T | buriNative$Var x => T | _ => F)
End
Definition bound_args_def:
 bound_args (rho:env) es =
   (!s. MEM (buriNative$Var s) es ==> rho s <> NONE)
End
Inductive DOrd:
 (!f pre. DOrd f pre [] (buriNative$Call f pre)) /\
 (!f pre a rest target. DOrd f (pre ++ [a]) rest target ==>
    DOrd f pre (a::rest) target) /\
 (!f pre a rest name target.
    EVERY atom_syntax pre /\ ~MEM name (vars pre) /\ ~MEM name (vars rest) /\
    DOrd f (pre ++ [buriNative$Var name]) rest target ==>
    DOrd f pre (a::rest) (buriNative$Let name a target))
End
Definition never_completes_def:
 never_completes p op rho e st =
   (!out. ~buriEffectBigStep$ev p op rho e st out)
End
Definition no_lambda_def:
 no_lambda y =
   (case y of buriNative$Pair h _ => buriOrderCallPass$symbol_is "lambda" h = F
    | _ => T)
End
Definition covers_def:
 covers u ys =
   (!name. buriOrderCallCorrect$occurrences name u = 0 ==>
     EVERY (λy. buriOrderCallCorrect$occurrences name y = 0) ys)
End
Definition prefix_ok_def:
 prefix_ok r' xs =
   (EVERY (λy. buriOrderCallPass$simple y = T) r' \/ buriOrderCallPass$has_comp xs = F)
End
Definition target_shape_def:
 target_shape f N obj target =
   ((?args. obj = buriNative$Pair (buriNative$Symbol f) args /\
            buriNative$decode (SUC N) obj = SOME target) \/
    (?bs b. obj = buriNative$L [buriNative$Symbol "let*";bs;b]) \/
    (?b2 b. obj = buriNative$L [buriNative$Symbol "let";buriNative$L [b2];b]))
End

val goals = [
("atom_yields", ``!p op rho pre. EVERY atom_syntax pre ==> bound_args rho pre ==>
   ?vs. LIST_REL (buriEffectBigStep$yields p op rho) pre vs``),
 ("yields_fresh", ``!p op rho pre vs name x.
   LIST_REL (buriEffectBigStep$yields p op rho) pre vs ==>
   ~MEM name (vars pre) ==> EVERY atom_syntax pre ==>
   LIST_REL (buriEffectBigStep$yields p op (buriNative$bind rho name x)) pre vs``),
 ("lift_one", ``!p op rho f pre a post name st out.
   EVERY atom_syntax pre ==> bound_args rho pre ==>
   ~MEM name (vars pre) ==> ~MEM name (vars post) ==>
   (buriEffectBigStep$ev p op rho (buriNative$Call f (pre ++ (a::post))) st out <=>
    buriEffectBigStep$ev p op rho
      (buriNative$Let name a (buriNative$Call f (pre ++ (buriNative$Var name::post)))) st out)``),
 ("dord_preserves", ``!p op f pre rest target. DOrd f pre rest target ==>
   !rho st out. bound_args rho (pre ++ rest) ==>
   (buriEffectBigStep$ev p op rho (buriNative$Call f (pre ++ rest)) st out <=>
    buriEffectBigStep$ev p op rho target st out)``),
("dord_noncompletion", ``!p op f pre rest target. DOrd f pre rest target ==>
   !rho st. bound_args rho (pre ++ rest) ==>
     (never_completes p op rho (buriNative$Call f (pre ++ rest)) st <=>
      never_completes p op rho target st)``),
 ("elements_in_occ", ``!s t l x. buriNative$elements t = SOME l ==> MEM x l ==>
   buriOrderCallCorrect$occurrences s x <= buriOrderCallCorrect$occurrences s t``),
 ("dmany_vars", ``!d xs es. buriDecodeFacts$dmany d xs = SOME es ==>
   !s. MEM s (vars es) ==>
     ?x e. MEM x xs /\ d x = SOME e /\ MEM s (buriEffectContract$variables e)``),
 ("dbindings_vars", ``!d body xs e. buriDecodeFacts$dbindings d body xs = SOME e ==>
   !s. MEM s (buriEffectContract$variables e) ==>
     MEM s (buriEffectContract$variables body) \/
     (?x n a av. MEM x xs /\ buriNative$elements x = SOME [buriNative$Symbol n;av] /\
                 d av = SOME a /\ MEM s (buriEffectContract$variables a))``),
 ("dcases_vars", ``!d cs e. buriDecodeFacts$dcases d cs = SOME e ==>
   !s. MEM s (buriEffectContract$variables e) ==>
     ?c l y e'. MEM c cs /\ buriNative$elements c = SOME l /\ MEM y l /\
                d y = SOME e' /\ MEM s (buriEffectContract$variables e')``),
 ("and_vars", ``!es s.
   MEM s (buriEffectContract$variables
     (case FOLDR (\a tail. SOME (case tail of NONE => a | SOME b => buriNative$And a b)) NONE es of
        SOME e => e | NONE => buriNative$Lit (buriNative$Boolean T))) ==> MEM s (vars es)``),
 ("or_vars", ``!es s.
   MEM s (buriEffectContract$variables
     (FOLDR buriNative$Or (buriNative$Lit (buriNative$Boolean F)) es)) ==> MEM s (vars es)``),
 ("tail_occ", ``!s h tl x. buriOrderCallCorrect$occurrences s x <> 0 ==>
   buriOrderCallCorrect$occurrences s x <= buriOrderCallCorrect$occurrences s tl ==>
   buriOrderCallCorrect$occurrences s (buriNative$Pair h tl) <> 0``),
("decode_step_vars", ``!n.
   (!x e. buriNative$decode n x = SOME e ==>
     !s. MEM s (buriEffectContract$variables e) ==> buriOrderCallCorrect$occurrences s x <> 0) ==>
   !v e. buriNative$decode (SUC n) v = SOME e ==>
     !s. MEM s (buriEffectContract$variables e) ==> buriOrderCallCorrect$occurrences s v <> 0``),
 ("decode_vars", ``!n v e. buriNative$decode n v = SOME e ==>
   !s. MEM s (buriEffectContract$variables e) ==> buriOrderCallCorrect$occurrences s v <> 0``),
 ("decode_let1", ``!n v x b.
   buriNative$decode (SUC n) (L [Symbol "let";L [L [Symbol v;x]];b]) =
   (case buriNative$decode n b of
      SOME be => (case buriNative$decode n x of
                    SOME ae => SOME (buriNative$Let v ae be)
                  | NONE => NONE)
    | NONE => NONE)``),
 ("decode_star", ``!n bs b.
   buriNative$decode (SUC n) (L [Symbol "let*";bs;b]) =
   (case buriNative$elements bs of
      SOME ys => (case buriNative$decode n b of
                    SOME be => buriDecodeFacts$dbindings (buriNative$decode n) be ys
                  | NONE => NONE)
    | NONE => NONE)``),
 ("dmany_app", ``!d xs ys a b. buriDecodeFacts$dmany d xs = SOME a ==>
   buriDecodeFacts$dmany d ys = SOME b ==> buriDecodeFacts$dmany d (xs ++ ys) = SOME (a ++ b)``),
 ("dmany_cons", ``!d x xs es. buriDecodeFacts$dmany d (x::xs) = SOME es ==>
   ?e es'. d x = SOME e /\ buriDecodeFacts$dmany d xs = SOME es' /\ es = e::es'``),
 ("dmany_forall", ``!d P Q xs es. buriDecodeFacts$dmany d xs = SOME es ==> EVERY P xs ==>
   (!y e. P y ==> d y = SOME e ==> Q e) ==> EVERY Q es``),
 ("fresh_list", ``!n name ys es. buriDecodeFacts$dmany (buriNative$decode n) ys = SOME es ==>
   EVERY (\y. buriOrderCallCorrect$occurrences name y = 0) ys ==> ~MEM name (vars es)``),
("simple_atom", ``!n y e. buriOrderCallPass$simple y = T ==> no_lambda y ==>
   buriNative$decode n y = SOME e ==> atom_syntax e``),
 ("covers_args", ``!f args. covers (buriNative$L (buriNative$Symbol f::args)) args``),
 ("has_comp_cons", ``!x xs. buriOrderCallPass$has_comp (x::xs) =
   (~buriOrderCallPass$simple x \/ buriOrderCallPass$has_comp xs)``),
 ("merge_decode", ``!f N name x a obj term.
   "let*" <> f ==> "let" <> f ==>
   buriNative$decode (SUC N) x = SOME a ==> buriNative$decode (SUC (SUC N)) obj = SOME term ==>
   target_shape f N obj term ==>
   buriNative$decode (SUC (SUC N)) (buriOrderCallPass$merge_spec (buriNative$L [buriNative$Symbol name;x]) obj) =
     SOME (buriNative$Let name a term) /\
   target_shape f N (buriOrderCallPass$merge_spec (buriNative$L [buriNative$Symbol name;x]) obj) (buriNative$Let name a term)``),
 ("ord_decode", ``!f N. ~MEM f buriDecodeFacts$keywords ==>
   !xs r u obj. buriOrderCallPass$Ord xs r u obj ==>
   !r' pre rest. r = r' ++ [buriNative$Symbol f] ==>
   buriDecodeFacts$dmany (buriNative$decode N) (REVERSE r') = SOME pre ==>
   buriDecodeFacts$dmany (buriNative$decode N) xs = SOME rest ==>
   covers u (REVERSE r' ++ xs) ==> prefix_ok r' xs ==>
   EVERY no_lambda (REVERSE r' ++ xs) ==>
   ?term. DOrd f pre rest term /\ buriNative$decode (SUC (SUC N)) obj = SOME term /\
          target_shape f N obj term``),
 ("order_call_preserves", ``!gen N f args es st0 c st0' tr0.
   ~MEM f buriDecodeFacts$keywords ==>
   buriNative$decode (SUC N) (buriNative$L (buriNative$Symbol f::args)) = SOME (buriNative$Call f es) ==>
   EVERY no_lambda args ==>
   buriEffectBigStep$evapp buriOrderCallPass$P (buriOrderCallPass$op gen)
     "kl:_scm.order-call" [buriNative$L (buriNative$Symbol f::args)] st0
     (buriObserverEffects$Out (buriNative$Returned c) st0' tr0) ==>
   ?target. buriNative$decode (SUC (SUC N)) c = SOME target /\
   !p operation rho st out. bound_args rho es ==>
     (buriEffectBigStep$ev p operation rho (buriNative$Call f es) st out <=>
      buriEffectBigStep$ev p operation rho target st out)``),
 ("order_call_noncompletion", ``!gen N f args es st0 c st0' tr0.
   ~MEM f buriDecodeFacts$keywords ==>
   buriNative$decode (SUC N) (buriNative$L (buriNative$Symbol f::args)) = SOME (buriNative$Call f es) ==>
   EVERY no_lambda args ==>
   buriEffectBigStep$evapp buriOrderCallPass$P (buriOrderCallPass$op gen)
     "kl:_scm.order-call" [buriNative$L (buriNative$Symbol f::args)] st0
     (buriObserverEffects$Out (buriNative$Returned c) st0' tr0) ==>
   ?target. buriNative$decode (SUC (SUC N)) c = SOME target /\
   !p operation rho st. bound_args rho es ==>
     (buriOrderCallPreserve$never_completes p operation rho (buriNative$Call f es) st <=>
      buriOrderCallPreserve$never_completes p operation rho target st)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL OrderCallPreserve.OrderCallPreserve." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "OrderCallPreserve.OrderCallPreserve." goals;
val _ = export_theory();
