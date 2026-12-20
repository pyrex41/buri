open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     int_bitwiseTheory comparisonTheory stringTheory optionTheory
     buriJitFloatTheory buriJitMachineTheory buriJitEqualityTheory buriJitMemoryTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriKLParseTheory
     buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitDisplayTheory buriJitPrimitivesTheory buriJitProfileTheory buriJitLowerRelTheory;
val _ = new_theory "buriJitLowerPrim";

Definition exn_ok_def:
 exn_ok x msg = case x of XUser txt => (MAP binary_of_num txt = msg) | _ => T
End

Inductive PR:
 (!sealed E pt m d p q args args' s v v'.
   prim_rule_r (jit_rules sealed) jit_profile p args s = PDone (ORet v s) /\
   prim_step E pt m d q args' = ret_to m d v' /\ VR v v' ==>
   PR sealed E pt m d p q args args' s) /\
 (!sealed E pt m d p q args args' s x msg tv.
   prim_rule_r (jit_rules sealed) jit_profile p args s = PDone (OThrow x) /\
   prim_step E pt m d q args' = raise m msg tv /\ exn_ok x msg ==>
   PR sealed E pt m d p q args args' s)
End

Definition eqr_of_def:
 eqr_of r = if r then EqT else EqF
End

Definition vguard_def:
 vguard q args' = case q of buriJitMachine$PEq => EXISTS eq_safe_val args' | _ => T
End

val goals = [
 ("VR_bool_eq", ``!x y. x = y ==> VR (buriKLValue$VBool x) (buriJitMachine$VBool y)``),
 ("arith_int", ``!sealed E pt m d s p q iop x y.
   (!args. prim_rule_r (jit_rules sealed) jit_profile p args s =
           rule_arith_r (jit_rules sealed) jit_profile p iop args s) ==>
   prim_step E pt m d q [VFix x; VFix y] =
     (if fix_fits (iop x y) then ret_to m d (VFix (iop x y))
      else raise_s m "integer overflow") ==>
   PR sealed E pt m d p q [VNum (NInt x); VNum (NInt y)] [VFix x; VFix y] s``),
 ("p_add", ``!sealed E pt m d s a b a' b'. VR a a' ==> VR b b' ==>
   PR sealed E pt m d buriKLSyntax$PAdd buriJitMachine$PAdd [a;b] [a';b'] s``),
 ("p_sub", ``!sealed E pt m d s a b a' b'. VR a a' ==> VR b b' ==>
   PR sealed E pt m d buriKLSyntax$PSub buriJitMachine$PSub [a;b] [a';b'] s``),
 ("p_mul", ``!sealed E pt m d s a b a' b'. VR a a' ==> VR b b' ==>
   PR sealed E pt m d buriKLSyntax$PMul buriJitMachine$PMul [a;b] [a';b'] s``),
 ("p_pgt", ``!sealed E pt m d s a b a' b'. VR a a' ==> VR b b' ==>
   PR sealed E pt m d buriKLSyntax$PGt buriJitMachine$PGt [a;b] [a';b'] s``),
 ("p_plt", ``!sealed E pt m d s a b a' b'. VR a a' ==> VR b b' ==>
   PR sealed E pt m d buriKLSyntax$PLt buriJitMachine$PLt [a;b] [a';b'] s``),
 ("p_pge", ``!sealed E pt m d s a b a' b'. VR a a' ==> VR b b' ==>
   PR sealed E pt m d buriKLSyntax$PGe buriJitMachine$PGe [a;b] [a';b'] s``),
 ("p_ple", ``!sealed E pt m d s a b a' b'. VR a a' ==> VR b b' ==>
   PR sealed E pt m d buriKLSyntax$PLe buriJitMachine$PLe [a;b] [a';b'] s``),
 ("p_cons", ``!sealed E pt m d s a b a' b'. VR a a' ==> VR b b' ==>
   PR sealed E pt m d buriKLSyntax$PCons buriJitMachine$PCons [a;b] [a';b'] s``),
 ("p_hd", ``!sealed E pt m d s a a'. VR a a' ==>
   PR sealed E pt m d buriKLSyntax$PHd buriJitMachine$PHd [a] [a'] s``),
 ("p_tl", ``!sealed E pt m d s a a'. VR a a' ==>
   PR sealed E pt m d buriKLSyntax$PTl buriJitMachine$PTl [a] [a'] s``),
 ("p_consp", ``!sealed E pt m d s a a'. VR a a' ==>
   PR sealed E pt m d buriKLSyntax$PConsP buriJitMachine$PConsp [a] [a'] s``),
 ("p_numberp", ``!sealed E pt m d s a a'. VR a a' ==>
   PR sealed E pt m d buriKLSyntax$PNumberP buriJitMachine$PNumberp [a] [a'] s``),
 ("p_stringp", ``!sealed E pt m d s a a'. VR a a' ==>
   PR sealed E pt m d buriKLSyntax$PStringP buriJitMachine$PStringp [a] [a'] s``),
 ("text_eqb_same", ``!t u. buriJitBytecode$text_eqb (MAP binary_of_num t) (MAP binary_of_num u) =
   buriKLSyntax$text_eqb t u``),
 ("eq_core", ``!R h n a b a' b' hb f. VR a a' ==> VR b b' ==>
   EXISTS eq_safe_val [a';b'] = T ==>
   ?r. eq_depth_r R jit_profile h (SUC n) a b = SOME r /\
       eq_val hb (SUC f) a' b' = eqr_of r``),
 ("p_eq", ``!sealed E pt m d s a b a' b'. VR a a' ==> VR b b' ==>
   EXISTS eq_safe_val [a';b'] = T ==>
   PR sealed E pt m d buriKLSyntax$PEqual buriJitMachine$PEq [a;b] [a';b'] s``),
 ("eq_signed_zero", ``buriJitFloat$eqv 0 9223372036854775808 = T /\
   jit_order buriKLSyntax$PEqual (buriJitFloat$compare 0 9223372036854775808) = T``),
 ("prim_agree", ``!sealed E pt m d p q args args' s.
   pmap p = SOME q ==> LIST_REL VR args args' ==> LENGTH args = prim_arity p ==>
   vguard q args' = T ==> PR sealed E pt m d p q args args' s``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitLowerPrim.JitLowerPrim." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitLowerPrim.JitLowerPrim." goals;
val _ = export_theory();
