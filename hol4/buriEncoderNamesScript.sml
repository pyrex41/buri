open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     buriResolveTheory buriWireTheory buriEncoderTheory;
val _ = new_theory "buriEncoderNames";

(* Use the same character representation as the wire decoder. *)
Datatype:
 named = NLiteral evalue | NError wstr | NVariable wstr
       | NBranch named named named | NBind wstr named named
       | NPrimitive operation named named | NInvoke efunction named named
End
Datatype:
 ndefinition = NDefn (wstr list) named
End
Definition nparams_def:
 nparams (NDefn ps e) = ps
End
Definition nexpression_def:
 nexpression (NDefn ps e) = e
End
Definition nupdate_def:
 nupdate (env:wstr -> evalue option) x v y = if y = x then SOME v else env y
End
Definition narguments_def:
 narguments params x y name =
   case buriResolve$lookup name params of
     SOME i => buriEncoder$lookup [x;y] i
   | NONE => NONE
End

(* The source resolver.  Failure to resolve any child is represented by NONE. *)
Definition nresolve_def:
 (nresolve scope (NLiteral v) = SOME (ELit v)) /\
 (nresolve scope (NError s) = SOME (EFail s)) /\
 (nresolve scope (NVariable x) = OPTION_MAP EVar (buriResolve$lookup x scope)) /\
 (nresolve scope (NBranch c a b) =
    case (nresolve scope c,nresolve scope a,nresolve scope b) of
      (SOME c',SOME a',SOME b') => SOME (EIf c' a' b')
    | _ => NONE) /\
 (nresolve scope (NBind x a b) =
    case (nresolve scope a,nresolve (x::scope) b) of
      (SOME a',SOME b') => SOME (ELet a' b')
    | _ => NONE) /\
 (nresolve scope (NPrimitive p a b) =
    case (nresolve scope a,nresolve scope b) of
      (SOME a',SOME b') => SOME (EOp p a' b')
    | _ => NONE) /\
 (nresolve scope (NInvoke f a b) =
    case (nresolve scope a,nresolve scope b) of
      (SOME a',SOME b') => SOME (ECall f a' b')
    | _ => NONE)
End

Definition nvalue_of_def:
 (nvalue_of NONE = Stuck) /\
 (nvalue_of (SOME v) = Returned v)
End
Definition ncontinue_def:
 (ncontinue (Returned v) k = k v) /\
 (ncontinue Stuck k = Stuck) /\
 (ncontinue Exhausted k = Exhausted)
End
Definition neval_def:
 (neval 0 prog env e = Exhausted) /\
 (neval (SUC n) prog env (NLiteral v) = Returned v) /\
 (neval (SUC n) prog env (NError s) = Stuck) /\
 (neval (SUC n) prog env (NVariable x) = nvalue_of (env x)) /\
 (neval (SUC n) prog env (NBranch c a b) =
    ncontinue (neval n prog env c)
      (\v. case v of EBoolean flag => neval n prog env (if flag then a else b)
                    | _ => Stuck)) /\
 (neval (SUC n) prog env (NBind x a b) =
    ncontinue (neval n prog env a)
      (\v. neval n prog (nupdate env x v) b)) /\
 (neval (SUC n) prog env (NPrimitive p a b) =
    ncontinue (neval n prog env a) (\x.
      ncontinue (neval n prog env b) (\y. nvalue_of (primitive p x y)))) /\
 (neval (SUC n) prog env (NInvoke f a b) =
    ncontinue (neval n prog env a) (\x.
      ncontinue (neval n prog env b) (\y.
        neval n prog (narguments (nparams (prog f)) x y)
          (nexpression (prog f)))))
End
Definition ncorresponds_def:
 ncorresponds (scope:wstr list) (env:wstr -> evalue option) (stack:evalue list) <=>
   !x i. buriResolve$lookup x scope = SOME i ==> env x = buriEncoder$lookup stack i
End
Definition nprogram_resolves_def:
 nprogram_resolves (prog:efunction -> ndefinition) <=>
   !f. nresolve (nparams (prog f)) (nexpression (prog f)) = SOME (encbody f)
End

val goals = [
 ("update_corresponds", ``!scope env stack x v.
    ncorresponds scope env stack ==>
    ncorresponds (x::scope) (nupdate env x v) (v::stack)``),
 ("arguments_correspond", ``!params x y.
    ncorresponds params (narguments params x y) [x;y]``),
 ("resolve_preserves", ``!fuel prog. nprogram_resolves prog ==>
    !e scope env stack lowered.
      nresolve scope e = SOME lowered ==> ncorresponds scope env stack ==>
      neval fuel prog env e = eval fuel stack lowered``),
 ("program_preserves", ``!prog. nprogram_resolves prog ==>
    !f x y fuel.
      neval fuel prog (narguments (nparams (prog f)) x y)
        (nexpression (prog f)) =
      eval fuel [x;y] (encbody f)``),
 ("program_encoder_total", ``!prog. nprogram_resolves prog ==>
    !d. ?fuel. neval fuel prog
      (narguments (nparams (prog EDatum)) (EData d) (ENumber 0))
      (nexpression (prog EDatum)) = Returned (EText (capture d))``),
 ("program_encoder_unique", ``!prog. nprogram_resolves prog ==>
    !d fuel v. neval fuel prog
      (narguments (nparams (prog EDatum)) (EData d) (ENumber 0))
      (nexpression (prog EDatum)) = Returned v ==> v = EText (capture d)``)
];
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL EncoderNames.EncoderNames." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals;
val _ = buriTerm.emit "EncoderNames.EncoderNames." goals;
val _ = export_theory();
