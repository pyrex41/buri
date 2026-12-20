open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKRefTheory buriJitEqBudgetTheory buriJitEqBudgetStepTheory buriJitEqBudgetWalkTheory;
val _ = new_theory "buriJitEqBudgetCore";
val _ = numLib.prefer_num();

Definition eq_budget_closed_statement_def:
 eq_budget_closed_statement R <=>
   !pf h cs.
     (!x y. num_cmp pf PEqual x y = num_cmp pf PEqual y x) ==>
     (!x y z. num_cmp pf PEqual x y = T ==> num_cmp pf PEqual y z = T ==>
              num_cmp pf PEqual x z = T) ==>
     ALL_DISTINCT cs ==> buriJitEqBudgetStep$closed_in h cs ==>
     !a b. din (\l. MEM l cs) a ==> din (\l. MEM l cs) b ==>
     !d. SUC (LENGTH cs) <= d ==>
       eq_depth_r R pf h d a b = eq_depth_r R pf h (SUC (LENGTH cs)) a b
End

val goals = [
("din_ptrs", “!A v l. buriJitEqBudgetStep$din A v ==>
   MEM l (buriJitEqBudgetWalk$data_ptrs v) ==> A l”),
 ("closed_bridge", “!h cs. buriJitEqBudgetStep$closed_in h cs ==>
   buriJitEqBudgetWalk$closed_in h cs”),
 ("core_settled", “!R P.
   (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
   (!x y z. num_cmp P PEqual x y = T ==> num_cmp P PEqual y z = T ==>
            num_cmp P PEqual x z = T) ==>
   !k h cs. ALL_DISTINCT cs ==> buriJitEqBudgetStep$closed_in h cs ==>
   LENGTH cs = k ==> !p q. MEM p cs ==> MEM q cs ==> p <> q ==>
   buriJitEqBudgetStep$settled R P h k p q”),
 ("cells_closed", “!R P.
   (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
   (!x y z. num_cmp P PEqual x y = T ==> num_cmp P PEqual y z = T ==>
            num_cmp P PEqual x z = T) ==>
   !h cs. ALL_DISTINCT cs ==> buriJitEqBudgetStep$closed_in h cs ==>
   !p q. MEM p cs ==> MEM q cs ==> p <> q ==> !d. LENGTH cs <= d ==>
   cellcmp R P h d p q = cellcmp R P h (LENGTH cs) p q”),
("eq_depth_same_in", “!R pf h A d d'.
   (!p q. A p ==> A q ==> p <> q ==>
     cellcmp R pf h d p q = cellcmp R pf h d' p q) ==>
   !a b. din A a ==> din A b ==>
     eq_depth_r R pf h (SUC d) a b = eq_depth_r R pf h (SUC d') a b”),
 ("eq_budget_closed", “!R. eq_budget_closed_statement R”),
 ("vok_din", “!n v. vok n v ==> din (\l. MEM l (GENLIST I n)) v”),
 ("all_closed", “!h. EVERY (lok (LENGTH h)) h ==>
   buriJitEqBudgetStep$closed_in h (GENLIST I (LENGTH h))”),
("seq_len", “!(s:num) n. LENGTH (GENLIST (\i. s + i) n) = n”),
 ("eq_core_all", “!R. eq_core_statement R”),
 ("eq_core", “!sealed. eq_core_statement (jit_rules sealed)”),
 ("eq_budget", “!sealed. eq_budget_statement sealed”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitEqBudgetCore.JitEqBudgetCore." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEqBudgetCore.JitEqBudgetCore." goals;
val _ = export_theory();
