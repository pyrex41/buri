open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory pairTheory;
val _ = new_theory "buriEquality";

Datatype:
  eterm = EVar num | EConst num | EApp eterm eterm
End
Datatype:
  certificate = Refl eterm | Sym certificate | Trans certificate certificate
              | Cong certificate certificate | Instance num (eterm list)
End
Definition term_eq_dec_def:
  term_eq_dec (a:eterm) b = (a = b)
End
Definition lookup_def:
  lookup xs n = if n < LENGTH xs then SOME (EL n xs) else NONE
End
Definition substitute_def:
  (substitute sigma (EVar n) =
    case lookup sigma n of SOME t => t | NONE => EVar n) /\
  (substitute sigma (EConst n) = EConst n) /\
  (substitute sigma (EApp f x) = EApp (substitute sigma f) (substitute sigma x))
End
Definition check_def:
  (check rules (Refl a) = SOME (a,a)) /\
  (check rules (Sym q) =
    case check rules q of SOME (a,b) => SOME (b,a) | NONE => NONE) /\
  (check rules (Trans q r) =
    case (check rules q,check rules r) of
      (SOME (a,b),SOME (c,d)) => if term_eq_dec b c then SOME (a,d) else NONE
    | _ => NONE) /\
  (check rules (Cong q r) =
    case (check rules q,check rules r) of
      (SOME (a,b),SOME (c,d)) => SOME (EApp a c,EApp b d)
    | _ => NONE) /\
  (check rules (Instance n sigma) =
    case lookup rules n of
      SOME (a,b) => SOME (substitute sigma a,substitute sigma b)
    | NONE => NONE)
End
Definition denote_def:
  (denote cs ap rho (EVar n) = rho n) /\
  (denote cs ap rho (EConst n) = cs n) /\
  (denote cs ap rho (EApp f x) = ap (denote cs ap rho f) (denote cs ap rho x))
End
Definition valid_def:
  valid cs ap eqn <=> !rho. denote cs ap rho (FST eqn) = denote cs ap rho (SND eqn)
End
Definition substituted_env_def:
  substituted_env cs ap rho sigma n =
    case lookup sigma n of SOME t => denote cs ap rho t | NONE => rho n
End

(* The interpretation domain is polymorphic. In Rocq, constants 0 already
   witnesses its inhabitation. Decidable term equality is HOL equality here.
   The correspondence of that decision procedure still needs review. *)
(* The dependent sum is represented by its decision bit and a separate
   correspondence obligation. It is not an additional source theorem. *)
val decision_spec = ``!a b. (term_eq_dec a b ==> a = b) /\
                            (~term_eq_dec a b ==> a <> b)``
val _ = if type_of decision_spec = bool andalso null (free_vars decision_spec)
        then print "BURI_OBLIGATION Equality.term_eq_dec UNKNOWN\n"
        else raise Fail "term_eq_dec"
val goals = [
 ("term_eq_dec", decision_spec),

 ("substitution_correct",
  ``!(cs:num -> 'a) (ap:'a -> 'a -> 'a) t sigma rho.
      denote cs ap rho (substitute sigma t) =
      denote cs ap (substituted_env cs ap rho sigma) t``),
 ("check_sound_under_rules",
  ``!(cs:num -> 'a) (ap:'a -> 'a -> 'a) rules.
      (!a b. MEM (a,b) rules ==> valid cs ap (a,b)) ==>
      !p a b. check rules p = SOME (a,b) ==> valid cs ap (a,b)``)
]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso
     length (type_vars_in_term tm) = (if id = "term_eq_dec" then 0 else 1)
  then print ("BURI_GOAL Equality." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "Equality." goals;
val _ = export_theory();
