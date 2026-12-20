open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory comparisonTheory buriJitBytecodeTheory buriJitFloatTheory
     buriJitMachineTheory;
val _ = new_theory "buriJitEquality";

(* JitBytecode.v 315–399. text_eqb and its two goals live with the codec. *)
Definition fix_min_def:
 fix_min = (-2305843009213693952:int)
End
Definition fix_max_def:
 fix_max = (2305843009213693951:int)
End
Definition fix_fits_def:
 fix_fits z = (fix_min <= z /\ z <= fix_max)
End
Definition is_number_def:
 is_number v = case v of VFix _ => T | VReal _ => T | _ => F
End
Definition number_def:
 number v = case v of VFix z => of_Z z | VReal b => b | _ => 0
End
Definition compare_fix_real_def:
 compare_fix_real (i:int) b =
   case classify b of
     CNan => NONE
   | CInf neg => SOME (if neg then GREATER else LESS)
   | _ => (case ratio b of
       NONE => NONE
     | SOME (neg,n,den) =>
         let x = i * den; y = if neg then -n else n in
         SOME (if x < y then LESS else if x = y then EQUAL else GREATER))
End

(* Only objects with untracked identity can have an unknown answer. *)
Definition same_def:
 same a b = case a,b of
   VPair _ _,VPair _ _ => NONE
 | VStr _,VStr _ => NONE
 | VReal _,VReal _ => NONE
 | _ => SOME (a = b)
End

Datatype:
 eqr = EqT | EqF | EqIdentity | EqCycle
End
Definition eq_list_def:
 (eq_list (f:jitval -> jitval -> eqr) [] [] = EqT) /\
 (eq_list f (x::xs) (y::ys) =
   case f x y of EqT => eq_list f xs ys | r => r) /\
 (eq_list f _ _ = EqF)
End

(* Pair descent is structural. Only following vector contents calls next. *)
Definition eq_go_def:
 (eq_go h next (VPair a1 a2) (VPair b1 b2) =
     (case eq_go h next a1 b1 of EqT => eq_go h next a2 b2 | r => r)) /\
 (eq_go h next a b = case a,b of
   VFix x,VReal y => if compare_fix_real x y = SOME EQUAL then EqT else EqF
 | VReal x,VFix y => if compare_fix_real y x = SOME EQUAL then EqT else EqF
 | VReal x,VReal y =>
     if is_nan x /\ is_nan y then EqIdentity else if eqv x y then EqT else EqF
 | VStr x,VStr y => if text_eqb x y then EqT else EqF
 | VVec x,VVec y =>
     if x = y then EqT else
       (case tget x h,tget y h of
          SOME (OVec xs),SOME (OVec ys) => eq_list next xs ys
        | _ => EqCycle)
 | VBytes x,VBytes y =>
     if x = y then EqT else
       (case tget x h,tget y h of
          SOME (OBytes xs),SOME (OBytes ys) => if xs = ys then EqT else EqF
        | _ => EqCycle)
 | _ => if a = b then EqT else EqF)
Termination
 WF_REL_TAC `measure (\(h,next,a,b). jitval_size a)` >> simp [jitval_size_def] >> rpt strip_tac >> gvs [jitval_size_def] >> decide_tac
End
Definition eq_val_def:
 (eq_val h 0 = (\a b. EqCycle)) /\
 (eq_val h (SUC f) = eq_go h (eq_val h f))
End
Definition eq_fuel_def:
 eq_fuel = (4096:num)
End

val _ = export_theory ();
