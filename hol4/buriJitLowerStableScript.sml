open HolKernel Parse boolLib bossLib arithmeticTheory listTheory
     buriJitLowerKontTheory;
val _ = new_theory "buriJitLowerStable";

(* The four Rocq projections select the right-associated conjuncts. *)
val k_stable = ``
 (!c fp st cs w opnd r k. KD c fp st cs w opnd r k ==> !st'.
    (!a. ~w a ==> slotv st a = slotv st' a) ==> KD c fp st' cs w opnd r k) /\
 (!c fp st cs w gd l r k. TK c fp st cs w gd l r k ==> !st'.
    (!a. ~w a ==> slotv st a = slotv st' a) ==> TK c fp st' cs w gd l r k) /\
 (!c fp st cs w dst r k. KC c fp st cs w dst r k ==> !st'.
    (!a. ~w a ==> slotv st a = slotv st' a) ==> KC c fp st' cs w dst r k) /\
 (!fp st cs k. RK fp st cs k ==> !st'.
    (!a. a < fp ==> slotv st a = slotv st' a) ==> RK fp st' cs k)``;
val [kd_stable,tk_stable,kc_stable,rk_stable] = strip_conj k_stable;

val goals = [
 ("MEnv_stable", ``!fp st st' g rho w. MEnv fp st g rho ==> Prot g fp w ==>
   (!a. ~w a ==> slotv st a = slotv st' a) ==> MEnv fp st' g rho``),
 ("DoneR_stable", ``!c fp st st' w vs os. DoneR c fp st vs os ==>
   EVERY (o_safe fp w) os ==>
   (!a. ~w a ==> slotv st a = slotv st' a) ==> DoneR c fp st' vs os``),
 ("ArgsAt_stable", ``!st st' a0 vs. ArgsAt st a0 vs ==>
   (!a. a0 <= a ==> a < a0 + LENGTH vs ==> slotv st a = slotv st' a) ==>
   ArgsAt st' a0 vs``),
 ("loc_range", ``!ms i n t. EVERY (\m. n + 2 <= SND m /\ SND m < t) ms ==>
   loc ms i = i \/ (n + 2 <= loc ms i /\ loc ms i < t)``),
 ("ParamAt_stable", ``!fp st st' ms i vs. ParamAt fp st ms i vs ==>
    (!j. i <= j ==> j < i + LENGTH vs ==>
      slotv st (fp + loc ms j) = slotv st' (fp + loc ms j)) ==>
    ParamAt fp st' ms i vs``),
 ("K_stable", k_stable),
 ("KD_stable", kd_stable),
 ("TK_stable", tk_stable),
 ("KC_stable", kc_stable),
 ("RK_stable", rk_stable)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitLowerStable.JitLowerStable." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitLowerStable.JitLowerStable." goals;
val _ = export_theory();
