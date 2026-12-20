open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriNativeTheory buriNativeSimulationTheory;
val _ = new_theory "buriEqualityInductionOracle";

Definition defined_lookup_def:
 defined_lookup ds defined =
   (!s. defined s = IS_SOME (lookup ds s))
End

(* The local argument traversal is made mutually recursive with step. *)
Definition step_def:
 (step defined r (rho:env) (Lit v) = SOME v) /\
 (step defined r rho (Var s) = rho s) /\
 (step defined r rho (If c a b) =
   case step defined r rho c of
     NONE => NONE
   | SOME x => if x = Boolean F then step defined r rho b else step defined r rho a) /\
 (step defined r rho (Let s a b) =
   case step defined r rho a of
     NONE => NONE | SOME x => step defined r (bind rho s x) b) /\
 (step defined r rho (And a b) =
   case step defined r rho a of
     NONE => NONE
   | SOME x => if x = Boolean F then SOME (Boolean F) else step defined r rho b) /\
 (step defined r rho (Or a b) =
   case step defined r rho a of
     NONE => NONE
   | SOME x => if x = Boolean F then step defined r rho b else SOME x) /\
 (step defined r rho (Call s es) =
   case step_many defined r rho es of
     NONE => NONE
   | SOME vs => if defined s then r s vs
                else (case external s vs of Returned v => SOME v | _ => NONE)) /\
 (step_many defined r rho [] = SOME []) /\
 (step_many defined r rho (e::es) =
   case (step defined r rho e,step_many defined r rho es) of
     (SOME v,SOME vs) => SOME (v::vs) | _ => NONE)
End

Definition oracle_def:
 (oracle ds defined 0 s vs = NONE) /\
 (oracle ds defined (SUC k) s vs =
   case lookup ds s of
     NONE => NONE
   | SOME d => if LENGTH (params d) = LENGTH vs then
       step defined (oracle ds defined k) (arguments (params d) vs) (body d)
     else NONE)
End
Definition below_def:
 below (r1:string -> value list -> value option) r2 =
   (!s vs v. r1 s vs = SOME v ==> r2 s vs = SOME v)
End

(* Prop-valued dependent eliminator with proof arguments as premises. *)
Definition expr_rect'_def:
 expr_rect' P =
   ((!v. P (Lit v)) ==>
    (!s. P (Var s)) ==>
    (!c a b. P c ==> P a ==> P b ==> P (If c a b)) ==>
    (!s a b. P a ==> P b ==> P (Let s a b)) ==>
    (!a b. P a ==> P b ==> P (And a b)) ==>
    (!a b. P a ==> P b ==> P (Or a b)) ==>
    (!s es. (!e. MEM e es ==> P e) ==> P (Call s es)) ==>
    !e. P e)
End

val goals = [
 ("expr_rect'", “!P. expr_rect' P”),

 ("step_mono", ``!defined r1 r2. below r1 r2 ==>
   !e rho v. step defined r1 rho e = SOME v ==> step defined r2 rho e = SOME v``),
 ("oracle_succ", ``!ds defined k. below (oracle ds defined k) (oracle ds defined (SUC k))``),
 ("oracle_mono", ``!ds defined k m. k <= m ==> below (oracle ds defined k) (oracle ds defined m)``),
 ("many_oracle", ``!ds defined r n rho es vs.
   (!e v. eval n (lookup ds) rho e = Returned v ==> step defined r rho e = SOME v) ==>
   many n (lookup ds) rho es = Values vs ==>
   step_many defined r rho es = SOME vs``),
 ("eval_oracle", ``!ds defined. defined_lookup ds defined ==> !n rho e v.
   eval n (lookup ds) rho e = Returned v ==>
   step defined (oracle ds defined n) rho e = SOME v``),
 ("defined_names", ``!ds s. EXISTS (\x. s = x) (MAP FST ds) = IS_SOME (lookup ds s)``),
 ("oracle_unfold", ``!ds defined k s vs d. lookup ds s = SOME d ==>
   oracle ds defined (SUC k) s vs =
     if LENGTH (params d) = LENGTH vs then
       step defined (oracle ds defined k) (arguments (params d) vs) (body d)
     else NONE``),
 ("inv_lit", ``!defined r rho w v. step defined r rho (Lit w) = SOME v ==> v = w``),
 ("inv_var", ``!defined r rho s v. step defined r rho (Var s) = SOME v ==> rho s = SOME v``),
 ("inv_if", ``!defined r rho c a b v. step defined r rho (If c a b) = SOME v ==>
   ?x. step defined r rho c = SOME x /\ step defined r rho (if x = Boolean F then b else a) = SOME v``),
 ("inv_let", ``!defined r rho s a b v. step defined r rho (Let s a b) = SOME v ==>
   ?x. step defined r rho a = SOME x /\ step defined r (bind rho s x) b = SOME v``),
 ("inv_and", ``!defined r rho a b v. step defined r rho (And a b) = SOME v ==>
   ?x. step defined r rho a = SOME x /\
     (if x = Boolean F then v = Boolean F else step defined r rho b = SOME v)``),
 ("inv_or", ``!defined r rho a b v. step defined r rho (Or a b) = SOME v ==>
   ?x. step defined r rho a = SOME x /\
     (if x = Boolean F then step defined r rho b = SOME v else v = x)``),
 ("inv_call", ``!defined r rho s es v. step defined r rho (Call s es) = SOME v ==>
   ?vs. LIST_REL (\e w. step defined r rho e = SOME w) es vs /\
     (if defined s then r s vs else
       (case external s vs of Returned w => SOME w | _ => NONE)) = SOME v``),
 ("forall2_cons", ``!(P:expr -> value -> bool) e es ws. LIST_REL P (e::es) ws ==>
   ?w ws'. ws = w::ws' /\ P e w /\ LIST_REL P es ws'``),
 ("forall2_nil", ``!(P:expr -> value -> bool) ws. LIST_REL P [] ws ==> ws = []``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EqualityInductionOracle.EqualityInductionOracle." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityInductionOracle.EqualityInductionOracle." goals;
val _ = export_theory();
