open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriCLWrappersTheory buriCLLoweringCaptureTheory buriCLLoweringTheory;
val _ = new_theory "buriCLContracts";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["body", "params", "is_obj", "other", "prim", "P", "N", "test", "op", "bs", "s", "k"];
Definition is_obj_def:
 is_obj v = (case v of buriCLLowering$VObj _ => T | _ => F)
End

Definition cl_host_ops_def:
 cl_host_ops (h:string -> buriCLLowering$sv list -> buriCLWrappers$cres) <=>
   (!a b. ?r. h "EQ" [a;b] = buriCLWrappers$CRet (buriCLWrappers$hb r) /\
      (r = T ==> a = b) /\
      ((buriCLLowering$symbolic a \/ buriCLLowering$symbolic b) = T ==> a = b ==> r = T)) /\
   (!a. ?r. h "TYPEP" [a;buriCLLowering$VSym "FIXNUM"] = buriCLWrappers$CRet (buriCLWrappers$hb r) /\
      (r = T ==> buriCLLowering$is_num a = T /\ h "INTEGERP" [a] = buriCLWrappers$CRet buriCLWrappers$host_true)) /\
   (!a. ?r. h "INTEGERP" [a] = buriCLWrappers$CRet (buriCLWrappers$hb r) /\ (r = T ==> buriCLLowering$is_num a = T)) /\
   (!a. h "NUMBERP" [a] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_num a))) /\
   (!a. h "CONSP" [a] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_cons a))) /\
   (!a. h "STRINGP" [a] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_str a))) /\
   (!a. ?r. h "ARRAYP" [a] = buriCLWrappers$CRet (buriCLWrappers$hb r) /\ (buriCLLowering$is_str a = T ==> r = T) /\
      (r = T ==> (buriCLLowering$is_str a \/ is_obj a) = T)) /\
   (!a. h "SYMBOLP" [a] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$symbolic a))) /\
   (!x y. h "STRING=" [buriCLLowering$VStr x;buriCLLowering$VStr y] = buriCLWrappers$CRet (buriCLWrappers$hb (x = y))) /\
   (!a. h "NOT" [a] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_nil a))) /\
   (!a. h "NULL" [a] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_nil a))) /\
   (!x a. h "EQUAL" [buriCLLowering$VStr x;a] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$sv_eqb (buriCLLowering$VStr x) a)) /\
          h "EQUAL" [a;buriCLLowering$VStr x] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$sv_eqb a (buriCLLowering$VStr x)))) /\
   (!n b. is_obj b = F ==> h "EQUAL" [buriCLLowering$VObj n;b] = buriCLWrappers$CRet buriCLLowering$VNil) /\
   (!a b. h "INTEGERP" [a] = buriCLWrappers$CRet buriCLWrappers$host_true ==> h "INTEGERP" [b] = buriCLWrappers$CRet buriCLWrappers$host_true ==>
      h "EQL" [a;b] = h "=" [a;b]) /\
   (!a b. buriCLLowering$is_num a = T ==> buriCLLowering$is_num b = T ==> h "=" [a;b] = h "=" [b;a]) /\
   (!n. h "=" [buriCLLowering$VNum n;buriCLLowering$VNum n] = buriCLWrappers$CRet buriCLWrappers$host_true)
End

Definition num_spec_def:
 num_spec h a b =
   if buriCLLowering$is_num a then (if buriCLLowering$sv_eqb a b then buriCLWrappers$CRet buriCLWrappers$host_true else h "=" [a;b])
   else buriCLWrappers$CRet buriCLLowering$VNil
End

Definition cl_kernel_ops_def:
 cl_kernel_ops (kern:string -> sv list -> 'a -> 'a out -> bool) =
   ((!v s res. kern "not" [v] s res <=> res = buriCLLowering$shen_not_result v s) /\
    (!v s res. kern "empty?" [v] s res <=>
       res = buriCLLowering$Ok (buriCLLowering$shen_bool (buriCLLowering$is_nil v)) s) /\
    (!s res. kern "fail" [] s res <=> res = buriCLLowering$Ok (buriCLLowering$VSym "shen.fail!") s))
End

Definition of_cres_def:
 of_cres r (s:'a) (res:'a out) =
   case r of
     buriCLWrappers$CRet v => res = buriCLLowering$Ok v s
   | buriCLWrappers$CRaise x => res = buriCLLowering$Raise x s
   | _ => F
End

Definition eventually_def:
 eventually (P:num -> bool) = (?N. !n. N <= n ==> P n)
End

Definition helpers_def:
 helpers = ["shen-cl.absequal";"shen-cl.numeric-equal"]
End

Definition kernel_fns_def:
 kernel_fns = ["not";"empty?";"fail"]
End

Definition run_helper_def:
 run_helper h f vs s res =
   case buriCLWrappers$assoc f buriCLWrappers$program of
     SOME (ps,[bod]) => LENGTH ps = LENGTH vs /\
       (?r. eventually (\n. buriCLWrappers$ceval n h (ZIP (ps,vs)) bod = r) /\ of_cres r s res)
   | _ => F
End

Definition host_rel_def:
 host_rel h kern f vs s res =
   if buriCLLowering$mem f helpers then run_helper h f vs s res
   else if buriCLLowering$mem f kernel_fns then kern f vs s res
   else of_cres (h f vs) s res
End

Definition captured_prim_def:
 captured_prim h kern other = buriCLWrappers$wrapped (host_rel h kern) other
End

Definition model_host_def:
 model_host f vs =
   case (f,vs) of
     ("EQ",[a;b]) => buriCLWrappers$CRet (buriCLWrappers$hb
       ((buriCLLowering$symbolic a \/ buriCLLowering$symbolic b) /\ buriCLLowering$sv_eqb a b))
   | ("TYPEP",[a;buriCLLowering$VSym "FIXNUM"]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_num a))
   | ("INTEGERP",[a]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_num a))
   | ("NUMBERP",[a]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_num a))
   | ("CONSP",[a]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_cons a))
   | ("STRINGP",[a]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_str a))
   | ("ARRAYP",[a]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_str a \/ is_obj a))
   | ("SYMBOLP",[a]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$symbolic a))
   | ("STRING=",[buriCLLowering$VStr x;buriCLLowering$VStr y]) => buriCLWrappers$CRet (buriCLWrappers$hb (x = y))
   | ("NOT",[a]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_nil a))
   | ("NULL",[a]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_nil a))
   | ("EQUAL",[a;b]) => buriCLWrappers$CRet (buriCLWrappers$hb (~is_obj a /\ buriCLLowering$sv_eqb a b))
   | ("EQL",[a;b]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$sv_eqb a b))
   | ("=",[a;b]) => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$sv_eqb a b))
   | _ => buriCLWrappers$CUnsup
End

Definition model_kernel_def:
 model_kernel f vs (s:'a) (res:'a out) =
   case (f,vs) of
     ("not",[v]) => res = buriCLLowering$shen_not_result v s
   | ("empty?",[v]) => res = buriCLLowering$Ok (buriCLLowering$shen_bool (buriCLLowering$is_nil v)) s
   | ("fail",[]) => res = buriCLLowering$Ok (buriCLLowering$VSym "shen.fail!") s
   | _ => F
End

Definition cl_step_ops_def:
 cl_step_ops h =
   ((!z. ?r. h "TYPEP" [buriCLWrappers$zs z;buriCLLowering$VSym "FIXNUM"] =
              buriCLWrappers$CRet (buriCLWrappers$hb r)) /\
    (!z. h "1+" [buriCLWrappers$zs z] = buriCLWrappers$CRet (buriCLWrappers$zs (z + 1))) /\
    (!z. h "1-" [buriCLWrappers$zs z] = buriCLWrappers$CRet (buriCLWrappers$zs (z - 1))))
End

Definition model_step_def:
 model_step f vs =
   case (f,vs) of
     ("TYPEP",[buriCLLowering$VNum _;buriCLLowering$VSym "FIXNUM"]) =>
       buriCLWrappers$CRet buriCLWrappers$host_true
   | ("1+",[buriCLLowering$VNum s]) =>
       (case buriCLWrappers$zinv s of SOME z => buriCLWrappers$CRet (buriCLWrappers$zs (z + 1))
        | NONE => buriCLWrappers$CUnsup)
   | ("1-",[buriCLLowering$VNum s]) =>
       (case buriCLWrappers$zinv s of SOME z => buriCLWrappers$CRet (buriCLWrappers$zs (z - 1))
        | NONE => buriCLWrappers$CUnsup)
   | _ => buriCLWrappers$CUnsup
End

val goals = [
("eq_exact", ``!h. cl_host_ops h ==> !a b.
   (buriCLLowering$symbolic a \/ buriCLLowering$symbolic b) = T ==> h "EQ" [a;b] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$sv_eqb a b))``),
 ("call1", ``!h m env g x a r. buriCLWrappers$plain g = T ==> buriCLWrappers$assoc g buriCLWrappers$program = NONE ==>
   x <> "T" ==> buriCLLowering$lookup x env = SOME a ==> h g [a] = r ==>
   buriCLWrappers$ceval (SUC (SUC m)) h env (buriCLWrappers$SL [buriCLWrappers$Sy g;buriCLWrappers$Sy x]) = r``),
 ("call2", ``!h m env g x y a b r. buriCLWrappers$plain g = T ==> buriCLWrappers$assoc g buriCLWrappers$program = NONE ==>
   x <> "T" ==> buriCLLowering$lookup x env = SOME a ==> y <> "T" ==> buriCLLowering$lookup y env = SOME b ==>
   h g [a;b] = r ==> buriCLWrappers$ceval (SUC (SUC m)) h env (buriCLWrappers$SL [buriCLWrappers$Sy g;buriCLWrappers$Sy x;buriCLWrappers$Sy y]) = r``),
 ("call2q", ``!h m env g x d a r. buriCLWrappers$plain g = T ==> buriCLWrappers$assoc g buriCLWrappers$program = NONE ==>
   x <> "T" ==> buriCLLowering$lookup x env = SOME a ==> h g [a;d] = r ==>
   buriCLWrappers$ceval (SUC (SUC m)) h env (buriCLWrappers$SL [buriCLWrappers$Sy g;buriCLWrappers$Sy x;buriCLWrappers$Q d]) = r``),
 ("call11", ``!h m env g g2 x a v r. buriCLWrappers$plain g = T ==> buriCLWrappers$assoc g buriCLWrappers$program = NONE ==>
   buriCLWrappers$plain g2 = T ==> buriCLWrappers$assoc g2 buriCLWrappers$program = NONE ==> x <> "T" ==> buriCLLowering$lookup x env = SOME a ==>
   h g2 [a] = buriCLWrappers$CRet v ==> h g [v] = r ==>
   buriCLWrappers$ceval (SUC (SUC (SUC m))) h env (buriCLWrappers$SL [buriCLWrappers$Sy g;buriCLWrappers$SL [buriCLWrappers$Sy g2;buriCLWrappers$Sy x]]) = r``),
 ("ce_t", ``!h m env. buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$Sy "T") = buriCLWrappers$CRet (buriCLWrappers$hb T)``),
 ("cond_bool", ``!h m env t b cs c. buriCLWrappers$ceval m h env t = buriCLWrappers$CRet (buriCLWrappers$hb c) ==>
   buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL (buriCLWrappers$Sy "COND"::buriCLWrappers$SL [t;b]::cs)) =
   (if c then buriCLWrappers$ceval m h env b else buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL (buriCLWrappers$Sy "COND"::cs)))``),
 ("and2_bool", ``!h m env x y c. buriCLWrappers$ceval m h env x = buriCLWrappers$CRet (buriCLWrappers$hb c) ==>
   buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL [buriCLWrappers$Sy "AND";x;y]) =
   (if c then buriCLWrappers$ceval m h env y else buriCLWrappers$CRet buriCLLowering$VNil)``),
("and3_bool", ``!h m env x y z c.
   ceval m h env x = CRet (hb c) ==>
   ceval (SUC m) h env (SL [Sy "AND";x;y;z]) =
   (if c then ceval (SUC m) h env (SL [Sy "AND";y;z]) else CRet buriCLLowering$VNil)``),
 ("if_bool", ``!h m env c a b k.
   ceval m h env c = CRet (hb k) ==>
   ceval (SUC m) h env (SL [Sy "IF";c;a;b]) =
   (if k then ceval m h env a else ceval m h env b)``),
 ("and2_hb", ``!h m env x y c d.
   ceval m h env x = CRet (hb c) ==> ceval m h env y = CRet (hb d) ==>
   ceval (SUC m) h env (SL [Sy "AND";x;y]) = CRet (hb (c /\ d))``),
 ("abs_symbolic_right", ``!h. cl_host_ops h ==> !a d n.
   symbolic d = T ==> 10 <= n ==>
   ceval n h (env2 a d) absequal_body = CRet (hb (sv_eqb a d))``),
 ("abs_symbolic_left", ``!h. cl_host_ops h ==> !a d n.
   symbolic d = T ==> 10 <= n ==>
   ceval n h (env2 d a) absequal_body = CRet (hb (sv_eqb d a))``),
 ("abs_string_right", ``!h. cl_host_ops h ==> !a x n. 10 <= n ==>
   ceval n h (env2 a (buriCLLowering$VStr x)) absequal_body =
   CRet (hb (sv_eqb a (buriCLLowering$VStr x)))``),
 ("abs_string_left", ``!h. cl_host_ops h ==> !a x n. 10 <= n ==>
   ceval n h (env2 (buriCLLowering$VStr x) a) absequal_body =
   CRet (hb (sv_eqb (buriCLLowering$VStr x) a))``),
 ("abs_numeric_right", ``!h. cl_host_ops h ==> !a m n. 10 <= n ==>
   ceval n h (env2 a (buriCLLowering$VNum m)) absequal_body = num_spec h a (buriCLLowering$VNum m)``),
 ("abs_numeric_left", ``!h. cl_host_ops h ==> !a m n. 10 <= n ==>
   ceval n h (env2 (buriCLLowering$VNum m) a) absequal_body = num_spec h a (buriCLLowering$VNum m)``),
 ("numeric_equal_value", ``!h. cl_host_ops h ==> !a m n. 10 <= n ==>
   ceval n h (env2 a (buriCLLowering$VNum m)) numeric_equal_body = num_spec h a (buriCLLowering$VNum m)``),
 ("prim_host", ``!h kern other f vs (s:'a) (outcome:'a out).
   is_wrapper f = F ==>
   (captured_prim h kern other f vs s outcome <=> host_rel h kern f vs s outcome)``),
 ("helper_value", ``!h f ps body vs R.
   buriCLWrappers$assoc f buriCLWrappers$program = SOME (ps,[body]) ==>
   LENGTH ps = LENGTH vs ==>
   (!n. 10 <= n ==> ceval n h (ZIP (ps,vs)) body = R) ==>
   !(s:'a) (outcome:'a out). run_helper h f vs s outcome <=> of_cres R s outcome``),
("prim_absequal", ``!h kern other a b R.
   (!n. 10 <= n ==> buriCLWrappers$ceval n h (buriCLWrappers$env2 a b) buriCLWrappers$absequal_body = R) ==>
   !s res. captured_prim h kern other "shen-cl.absequal" [a;b] s res <=> of_cres R s res``),
 ("prim_numeric", ``!h kern other a b R.
   (!n. 10 <= n ==> buriCLWrappers$ceval n h (buriCLWrappers$env2 a b) buriCLWrappers$numeric_equal_body = R) ==>
   !s res. captured_prim h kern other "shen-cl.numeric-equal" [a;b] s res <=> of_cres R s res``),
 ("prim_of_host", ``!h kern other f vs. buriCLWrappers$is_wrapper f = F ==>
   buriCLLowering$mem f helpers = F ==> buriCLLowering$mem f kernel_fns = F ==>
   !s res. captured_prim h kern other f vs s res <=> of_cres (h f vs) s res``),
 ("prim_kernel", ``!h kern other f vs. buriCLWrappers$is_wrapper f = F ==>
   buriCLLowering$mem f helpers = F ==> buriCLLowering$mem f kernel_fns = T ==>
   !s res. captured_prim h kern other f vs s res <=> kern f vs s res``),
 ("refine_chain", ``!h kern other f xs g ys g' ys'.
   args_refine (captured_prim h kern other) f xs g ys ==>
   (!s res. captured_prim h kern other g ys s res <=> captured_prim h kern other g' ys' s res) ==>
   args_refine (captured_prim h kern other) f xs g' ys'``),
 ("same_value", ``!h kern other f xs g ys R1 R2.
   (!s res. captured_prim h kern other f xs s res <=> of_cres R1 s res) ==>
   (!s res. captured_prim h kern other g ys s res <=> of_cres R2 s res) ==>
   R1 = R2 ==> !s res. captured_prim h kern other f xs s res <=> captured_prim h kern other g ys s res``),
 ("refine_det", ``!h kern other f xs g ys o1 o2.
   (!s res. captured_prim h kern other f xs s res <=> res = o1 s) ==>
   (!s res. captured_prim h kern other g ys s res <=> res = o2 s) ==>
   (!s. shen_test (o1 s) = cl_test (o2 s)) ==>
   args_refine (captured_prim h kern other) f xs g ys``),
 ("eq_value", ``!h kern other. cl_host_ops h ==> !a b.
   (buriCLLowering$symbolic a \/ buriCLLowering$symbolic b) = T ==>
   !s res. captured_prim h kern other "EQ" [a;b] s res <=>
     of_cres (buriCLWrappers$CRet (buriCLWrappers$hb (sv_eqb a b))) s res``),
 ("captured_contracts", ``!h kern other. cl_host_ops h ==> cl_kernel_ops kern ==>
   primitive_contracts (captured_prim h kern other)``),
 ("all_arity_unjustified", ``!hp other vs s x. LENGTH vs <> 1 ==>
   hp "CONSP" vs s (buriCLLowering$Raise x s) ==>
   ~pred_refines (buriCLWrappers$wrapped hp other) "cons?" "CONSP"``),
 ("captured_all_arity_false", ``!h (kern:string -> sv list -> 'a -> 'a out -> bool) other a b x (s:'a).
   h "CONSP" [a;b] = buriCLWrappers$CRaise x ==>
   ~pred_refines (captured_prim h kern other) "cons?" "CONSP"``),
 ("discharged_optimise_sound", ``!h kern other ce n v r.
   cl_host_ops h ==> cl_kernel_ops kern ==>
   buriCLLowering$run n (lowering_defs buriCLLoweringCapture$captured_lowering) ce OPT [v] = LOk r ==>
   qsafe v = T ==> buriCLWrappers$admission = SOME buriCLWrappers$program /\
   OptEquiv (captured_prim h kern other) other v r``),
("discharged_emit_if_refines", ``!h (kern:string -> sv list -> 'a -> 'a out -> bool) other ce n t th el sc r.
    cl_host_ops h ==> cl_kernel_ops kern ==>
    buriCLLowering$run n (buriCLLowering$lowering_defs buriCLLoweringCapture$captured_lowering) ce buriCLLowering$EMIT_IF [t; th; el; sc] = buriCLLowering$LOk r ==>
    buriCLWrappers$admission = SOME buriCLWrappers$program /\
    ((t = buriCLLowering$VSym "true" /\ ce th sc = buriCLLowering$LOk r) \/ (t = buriCLLowering$VSym "false" /\ ce el sc = buriCLLowering$LOk r) \/
     (?c a b. ce t sc = buriCLLowering$LOk c /\ ce th sc = buriCLLowering$LOk a /\ ce el sc = buriCLLowering$LOk b /\
       (buriCLLowering$qsafe c = T ==> !e s res. buriCLLowering$ev (captured_prim h kern other) other e r s res <=>
                                        buriCLLowering$shen_if (captured_prim h kern other) other e c a b s res)))``),
 ("model_host_ops", ``cl_host_ops model_host``),
 ("model_kernel_ops", ``cl_kernel_ops (model_kernel:string -> sv list -> 'a -> 'a out -> bool)``),
 ("model_world_contracts", ``!other.
    buriCLLowering$primitive_contracts (captured_prim model_host (model_kernel:string -> sv list -> 'a -> 'a out -> bool) other)``),
 ("ce_the", ``!h m env t x. buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL [buriCLWrappers$Sy "THE"; t; x]) = buriCLWrappers$ceval m h env x``),
 ("step_value", ``!h. cl_step_ops h ==> !g (res : int -> int). buriCLWrappers$plain g = T ==> buriCLWrappers$assoc g buriCLWrappers$program = NONE ==>
    (!z. h g [buriCLWrappers$zs z] = buriCLWrappers$CRet (buriCLWrappers$zs (res z))) ==>
    !z n. 10 <= n ==> buriCLWrappers$ceval n h [("X", buriCLWrappers$zs z)] (buriCLWrappers$step_body g) = buriCLWrappers$CRet (buriCLWrappers$zs (res z))``),
 ("increment_int", ``!h. cl_step_ops h ==> !z n. 10 <= n ==>
    buriCLWrappers$ceval n h [("X", buriCLWrappers$zs z)] (buriCLWrappers$step_body "1+") = buriCLWrappers$CRet (buriCLWrappers$zs (z + 1))``),
 ("decrement_int", ``!h. cl_step_ops h ==> !z n. 10 <= n ==>
    buriCLWrappers$ceval n h [("X", buriCLWrappers$zs z)] (buriCLWrappers$step_body "1-") = buriCLWrappers$CRet (buriCLWrappers$zs (z - 1))``),
 ("step_refines_rules", ``!h. cl_step_ops h ==> !Pr st z n. 10 <= n ==>
    buriKLPrimitives$rule_arith Pr buriKLSyntax$PAdd ($+)
      [buriKLValue$VNum (buriKLSyntax$NInt z); buriKLValue$VNum (buriKLSyntax$NInt 1)] st
      = buriKLPrimitives$ret (buriKLValue$VNum (buriKLSyntax$NInt (z + 1))) st /\
    buriKLPrimitives$rule_arith Pr buriKLSyntax$PAdd ($+)
      [buriKLValue$VNum (buriKLSyntax$NInt 1); buriKLValue$VNum (buriKLSyntax$NInt z)] st
      = buriKLPrimitives$ret (buriKLValue$VNum (buriKLSyntax$NInt (z + 1))) st /\
    buriKLPrimitives$rule_arith Pr buriKLSyntax$PSub ($-)
      [buriKLValue$VNum (buriKLSyntax$NInt z); buriKLValue$VNum (buriKLSyntax$NInt 1)] st
      = buriKLPrimitives$ret (buriKLValue$VNum (buriKLSyntax$NInt (z - 1))) st /\
    buriCLWrappers$ceval n h [("X", buriCLWrappers$zs z)] (buriCLWrappers$step_body "1+") = buriCLWrappers$CRet (buriCLWrappers$zs (z + 1)) /\
    buriCLWrappers$ceval n h [("X", buriCLWrappers$zs z)] (buriCLWrappers$step_body "1-") = buriCLWrappers$CRet (buriCLWrappers$zs (z - 1))``),
 ("model_step_ops", ``cl_step_ops model_step``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL CLContracts.CLContracts." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CLContracts.CLContracts." goals;
val _ = export_theory();
