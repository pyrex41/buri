open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKRefTheory integerTheory buriJitFloatTheory;
val _ = new_theory "buriJitEqBudget";
val _ = numLib.prefer_num();

Definition tol_cmp_def:
 tol_cmp (opid:prim) a b =
   (case (a,b) of
      (NFloat x,NFloat y) => x <= y + 1 /\ y <= x + 1
    | _ => F)
End

Definition tol_def:
 tol = (jit_profile with inexact_cmp := tol_cmp)
End

Definition cell_def:
 cell label next = [VNum (NFloat label); VVec next]
End

Definition h5_def:
 h5 = [cell 0 3; cell 1 2; cell 1 4; cell 2 0; cell 2 1]
End

Definition eq_budget_old_statement_def:
 eq_budget_old_statement (rules:port_rules) <=>
   !pf h d a b.
     EVERY (lok (LENGTH h)) h ==> vok (LENGTH h) a ==> vok (LENGTH h) b ==>
     SUC (LENGTH h) <= d ==>
     eq_depth_r rules pf h d a b = kl_eq_r rules pf h a b
End


Definition sc_def:
 sc = (1074:int)
End

Definition fval_def:
 fval b : (int # int) option =
   case buriJitFloat$rank (buriJitFloat$classify b) of
     NONE => NONE
   | SOME (i,s,e) =>
       SOME (i,s * (if e + sc < 0 then 0 else int_of_num (2 EXP (Num (e + sc)))))
End

Definition nval_def:
 nval x : (int # int) option =
   case x of
     NInt i => SOME (0,i * int_of_num (2 EXP (Num sc)))
   | NFloat b => fval b
End

Definition nan_def:
 nan = buriJitFloat$canonical_nan
End

Definition neg_zero_def:
 neg_zero = (9223372036854775808:num)
End

Definition cellcmp_def:
 cellcmp R pf h d p q =
   if p < LENGTH h /\ q < LENGTH h
   then list_eq (eq_depth_r R pf h d) (EL p h) (EL q h)
   else NONE
End

Definition eq_core_statement_def:
 eq_core_statement R <=>
   !pf h.
     (!x y. num_cmp pf PEqual x y = num_cmp pf PEqual y x) ==>
     (!x y z. num_cmp pf PEqual x y = T ==> num_cmp pf PEqual y z = T ==>
              num_cmp pf PEqual x z = T) ==>
     EVERY (lok (LENGTH h)) h ==>
     !p q. p <> q ==>
       cellcmp R pf h (LENGTH h) p q = cellcmp R pf h (SUC (LENGTH h)) p q
End

val goals = [
("h5_ok", ``EVERY (lok (LENGTH h5)) h5``),
 ("at_budget_6", ``!R. eq_depth_r R tol h5 6 (VVec 1) (VVec 3) = NONE``),
 ("at_budget_7", ``!R. eq_depth_r R tol h5 7 (VVec 1) (VVec 3) = SOME F``),
 ("kl_eq_h5", ``!R. kl_eq_r R tol h5 (VVec 1) (VVec 3) = NONE``),
 ("eq_budget_refuted", ``!R. ~eq_budget_old_statement R``),
 ("tol_symmetric", ``!x y. num_cmp tol PEqual x y = num_cmp tol PEqual y x``),
 ("tol_not_transitive", ``
   (num_cmp tol PEqual (NFloat 0) (NFloat 1) = T) /\
   (num_cmp tol PEqual (NFloat 1) (NFloat 2) = T) /\
   (num_cmp tol PEqual (NFloat 0) (NFloat 2) = F)``),
 ("list_eq_mono", ``!f g.
   (!u v y. f u v = SOME y ==> g u v = SOME y) ==>
   !xs ys y. list_eq f xs ys = SOME y ==> list_eq g xs ys = SOME y``),
("eq_depth_mono", ``!R P h d a b y.
    eq_depth_r R P h d a b = SOME y ==>
    eq_depth_r R P h (SUC d) a b = SOME y``),
("eq_depth_mono_le", ``!R P h d d' a b y.
    d <= d' ==> eq_depth_r R P h d a b = SOME y ==>
    eq_depth_r R P h d' a b = SOME y``),
("sc_eq", ``sc = (1074:int)``),
("sc_nonneg", ``(0:int) <= sc``),
("classify_fin_e", ``!b n m e.
    buriJitFloat$classify b = CFin n m e ==> -1074 <= e``),
("rank_facts", ``!b i s e.
    buriJitFloat$rank (buriJitFloat$classify b) = SOME (i,s,e) ==>
    (i <> 0 /\ s = 0 /\ e = 0) \/ (i = 0 /\ -1074 <= e)``),
("pow2_nz", ``!k:int. 0 <= k ==> int_of_num (2 EXP (Num k)) <> 0``),
("scale_eq", ``!s1 (e1:int) s2 (e2:int).
    -1074 <= e1 ==> -1074 <= e2 ==>
    (s1 * int_of_num (2 EXP (Num (e1 - (if e1 < e2 then e1 else e2)))) =
     s2 * int_of_num (2 EXP (Num (e2 - (if e1 < e2 then e1 else e2)))) <=>
     s1 * int_of_num (2 EXP (Num (e1 + sc))) =
     s2 * int_of_num (2 EXP (Num (e2 + sc))))``),
("jit_order_eq", ``!c. (jit_order PEqual c = T) <=> (c = SOME EQUAL)``),
("float_eq", ``!a b. (buriJitFloat$compare a b = SOME EQUAL) <=>
    (fval a = fval b) /\ fval a <> NONE``),
("int_float_eq", ``!i b. (compare_fix_real i b = SOME EQUAL) <=>
    (SOME (0:int, i * int_of_num (2 EXP (Num sc))) = fval b)``),
("jit_num_eq_iff", ``!x y. (num_cmp jit_profile PEqual x y = T) <=>
    (nval x = nval y) /\ nval x <> NONE``),
("jit_eq_per", ``buriJitKRef$jit_eq_per_statement``),
("nan_not_reflexive", ``num_cmp jit_profile PEqual (NFloat nan) (NFloat nan) = F``),
("zeros_equal", ``(num_cmp jit_profile PEqual (NFloat neg_zero) (NFloat 0) = T) /\
    (num_cmp jit_profile PEqual (NInt 0) (NFloat neg_zero) = T)``),
("big_int_exact", ``
    (num_cmp jit_profile PEqual (NInt 9007199254740993)
      (NFloat (buriJitFloat$of_Z 9007199254740992)) = F) /\
    (num_cmp jit_profile PEqual (NInt 9007199254740992)
      (NFloat (buriJitFloat$of_Z 9007199254740992)) = T) /\
    (num_cmp jit_profile PEqual (NFloat (buriJitFloat$of_Z 9007199254740993))
      (NFloat (buriJitFloat$of_Z 9007199254740992)) = T)``),
("list_eq_ext", “!f g. (!u v. f u v = g u v) ==>
    !xs ys. buriKLValue$list_eq f xs ys = buriKLValue$list_eq g xs ys”),
 ("eq_depth_same_cells", “!R pf h d d'.
    (!p q. p <> q ==> cellcmp R pf h d p q = cellcmp R pf h d' p q) ==>
    !a b. eq_depth_r R pf h (SUC d) a b = eq_depth_r R pf h (SUC d') a b”),
 ("cellcmp_step", “!R pf h d d'.
    (!p q. p <> q ==> cellcmp R pf h d p q = cellcmp R pf h d' p q) ==>
    !p q. cellcmp R pf h (SUC d) p q = cellcmp R pf h (SUC d') p q”),
 ("cellcmp_stable", “!R pf h n.
    (!p q. p <> q ==> cellcmp R pf h n p q = cellcmp R pf h (SUC n) p q) ==>
    !k p q. p <> q ==> cellcmp R pf h (k + n) p q = cellcmp R pf h n p q”),
 ("budget_from_step", “!R pf h n.
    (!p q. p <> q ==> cellcmp R pf h n p q = cellcmp R pf h (SUC n) p q) ==>
    !d a b. SUC n <= d ==> eq_depth_r R pf h d a b = eq_depth_r R pf h (SUC n) a b”),
 ("eq_budget_from_core", “!sealed. eq_core_statement (jit_rules sealed) ==> eq_budget_statement sealed”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitEqBudget.JitEqBudget." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEqBudget.JitEqBudget." goals;
val _ = export_theory();
