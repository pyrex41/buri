open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKRefTheory buriJitEqBudgetTheory rich_listTheory;
val _ = new_theory "buriJitEqBudgetStep";
val _ = numLib.prefer_num();

Definition din_def:
 (din A (VCons a b) = (din A a /\ din A b)) /\
 (din A (VVec l) = A l) /\
 (din A v = T)
End

Definition closed_in_def:
 closed_in h cs <=>
   !p. MEM p cs ==> p < LENGTH h /\ EVERY (din (\l. MEM l cs)) (EL p h)
End

Definition lok_in_def:
 lok_in h cs <=>
   !p. MEM p cs ==> p < LENGTH h ==> lok (LENGTH h) (EL p h)
End

Definition leaf_eq_def:
 (leaf_eq R pf (VNum x) (VNum y) = SOME (num_cmp pf PEqual x y)) /\
 (leaf_eq R pf (VSym x) (VSym y) = SOME (text_eqb x y)) /\
 (leaf_eq R pf (VStr x) (VStr y) = SOME (text_eqb x y)) /\
 (leaf_eq R pf (VBool x) (VBool y) = SOME (x=y)) /\
 (leaf_eq R pf VNil VNil = SOME T) /\
 (leaf_eq R pf (VCons a b) (VCons c d) =
   case leaf_eq R pf a c of SOME T => leaf_eq R pf b d | r => r) /\
 (leaf_eq R pf (VStream i) (VStream j) = SOME (i=j)) /\
 (leaf_eq R pf (VVec i) (VVec j) = SOME (i=j)) /\
 (leaf_eq R pf a b =
   if opaque_value a /\ opaque_value b then eq_opaque_r R a b else SOME F)
End

Definition rl_def:
 rl (y:num) x l = if l = y then x else l
End

Definition rd_def:
 (rd y x (VCons a b) = VCons (rd y x a) (rd y x b)) /\
 (rd y x (VVec l) = VVec (rl y x l)) /\
 (rd y x v = v)
End

Definition surg_from_def:
 (surg_from (cs:num list) y x i [] = []) /\
 (surg_from cs y x i (c::h) =
    (if EXISTS (\j. i = j) cs then MAP (rd y x) c else c) ::
    surg_from cs y x (SUC i) h)
End

Definition surgery_def:
 surgery cs y x h = surg_from cs y x 0 h
End

Definition least_true_def:
 least_true R pf h cs d x y <=>
   MEM x cs /\ MEM y cs /\ x <> y /\ cellcmp R pf h d x y = SOME T /\
   (!d' p q. d' < d ==> MEM p cs ==> MEM q cs ==> p <> q ==>
             cellcmp R pf h d' p q <> SOME T)
End

Definition settled_def:
 settled R pf h n p q <=>
   !d b. cellcmp R pf h d p q = SOME b ==> cellcmp R pf h n p q = SOME b
End

Definition num_per_def:
 num_per pf <=>
   (!x y. num_cmp pf PEqual x y = num_cmp pf PEqual y x) /\
   (!x y z. num_cmp pf PEqual x y = T ==> num_cmp pf PEqual y z = T ==>
            num_cmp pf PEqual x z = T)
End

val goals = [
("list_eq_true", ``
   !f xs ys. buriKLValue$list_eq f xs ys = SOME T <=>
     LIST_REL (\u v. f u v = SOME T) xs ys``),
 ("list_lift", ``
   !f g t A.
     (!u v b. A u ==> A v ==> f u v = SOME b ==> g (t u) (t v) = SOME b) ==>
     !xs ys b. EVERY A xs ==> EVERY A ys ==> buriKLValue$list_eq f xs ys = SOME b ==>
       buriKLValue$list_eq g (MAP t xs) (MAP t ys) = SOME b``),
 ("list_unlift", ``
   !f g t A.
     (!u v b. A u ==> A v ==> g (t u) (t v) = SOME b ==> f u v = SOME b) ==>
     !xs ys b. EVERY A xs ==> EVERY A ys ==>
       buriKLValue$list_eq g (MAP t xs) (MAP t ys) = SOME b ==>
       buriKLValue$list_eq f xs ys = SOME b``),
 ("in_remove_iff", ``
   !(y:num) p l. MEM p (FILTER (\n. n <> y) l) <=> MEM p l /\ p <> y``),
 ("remove_notin", ``
   !(y:num) l. ~MEM y l ==> FILTER (\n. n <> y) l = l``),
 ("remove_length", ``
   !(y:num) l. ALL_DISTINCT l ==> MEM y l ==>
     SUC (LENGTH (FILTER (\n. n <> y) l)) = LENGTH l``),
 ("remove_nodup", ``
   !(y:num) l. ALL_DISTINCT l ==> ALL_DISTINCT (FILTER (\n. n <> y) l)``),
 ("nth_surg_from", ``
   !cs y x h i n. oEL n (surg_from cs y x i h) =
     OPTION_MAP (\c. if EXISTS (\p. i + n = p) cs then MAP (rd y x) c else c)
       (oEL n h)``),
("in_existsb", ``!(p:num) cs. MEM p cs <=> (EXISTS (\l. p = l) cs = T)``),
 ("surgery_in", ``!cs y x h p. MEM p cs ==>
   oEL p (surgery cs y x h) = OPTION_MAP (MAP (rd y x)) (oEL p h)``),
 ("surgery_out", ``!cs y x h p. ~MEM p cs ==>
   oEL p (surgery cs y x h) = oEL p h``),
 ("surgery_length", ``!cs y x h. LENGTH (surgery cs y x h) = LENGTH h``),
 ("din_rd", ``!cs y x v. MEM x cs ==> x <> y ==> din (\l. MEM l cs) v ==>
   din (\l. MEM l (FILTER (\k. k <> y) cs)) (rd y x v)``),
 ("vok_rd", ``!n y x v. x < n ==> vok n v ==> vok n (rd y x v)``),
 ("closed_after", ``!h cs x y. closed_in h cs ==> MEM x cs ==> x <> y ==>
   closed_in (surgery cs y x h) (FILTER (\k. k <> y) cs) /\
   (lok_in h cs ==> lok_in (surgery cs y x h) (FILTER (\k. k <> y) cs))``),
 ("eq_cons", ``!R P H d a1 a2 b1 b2.
   eq_depth_r R P H (SUC d) (VCons a1 a2) (VCons b1 b2) =
   (case eq_depth_r R P H (SUC d) a1 b1 of
      SOME T => eq_depth_r R P H (SUC d) a2 b2
    | SOME F => SOME F
    | NONE => NONE)``),
("eq_vec", “!R P H d l1 l2.
   eq_depth_r R P H (SUC d) (VVec l1) (VVec l2) =
   (if l1 = l2 then SOME T
    else if l1 < LENGTH H then
      (if l2 < LENGTH H then
         buriKLValue$list_eq (eq_depth_r R P H d) (EL l1 H) (EL l2 H)
       else NONE)
    else NONE)”),
 ("opaque_sym", “!R a b. eq_opaque_r R a b = eq_opaque_r R b a”),
 ("opaque_rep", “!R a a' v. eq_opaque_r R a a' = SOME T ==>
   eq_opaque_r R a v = eq_opaque_r R a' v”),
 ("leaf_true_eq", “!R P H d u v. leaf_eq R P u v = SOME T ==>
   eq_depth_r R P H (SUC d) u v = SOME T”),
 ("leaf_rd", “!R P y x u v. leaf_eq R P u v = SOME T ==>
   leaf_eq R P (rd y x u) (rd y x v) = SOME T”),
 ("num_rep", “!P.
   (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
   (!x y z. num_cmp P PEqual x y = T ==> num_cmp P PEqual y z = T ==>
            num_cmp P PEqual x z = T) ==>
   !n n' m. num_cmp P PEqual n n' = T ==>
     num_cmp P PEqual n m = num_cmp P PEqual n' m”),
 ("leaf_sym", “!R P.
   (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
   !u v. leaf_eq R P u v = SOME T ==> leaf_eq R P v u = SOME T”),
 ("leaf_rep_l", “!R P.
   (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
   (!x y z. num_cmp P PEqual x y = T ==> num_cmp P PEqual y z = T ==>
            num_cmp P PEqual x z = T) ==>
   !H d u u' v. leaf_eq R P u u' = SOME T ==>
     eq_depth_r R P H d u v = eq_depth_r R P H d u' v”),
("leaf_rep_r", ``!R pf.
   (!i j. num_cmp pf PEqual i j = num_cmp pf PEqual j i) ==>
   (!i j k. num_cmp pf PEqual i j = T ==> num_cmp pf PEqual j k = T ==>
            num_cmp pf PEqual i k = T) ==>
   !H d u v v'. leaf_eq R pf v v' = SOME T ==>
   eq_depth_r R pf H d u v = eq_depth_r R pf H d u v'``),
 ("list_rep_l", ``!R pf.
   (!i j. num_cmp pf PEqual i j = num_cmp pf PEqual j i) ==>
   (!i j k. num_cmp pf PEqual i j = T ==> num_cmp pf PEqual j k = T ==>
            num_cmp pf PEqual i k = T) ==>
   !H d xs xs' ys. LIST_REL (\a a'. leaf_eq R pf a a' = SOME T) xs xs' ==>
   list_eq (eq_depth_r R pf H d) xs ys = list_eq (eq_depth_r R pf H d) xs' ys``),
 ("list_rep_r", ``!R pf.
   (!i j. num_cmp pf PEqual i j = num_cmp pf PEqual j i) ==>
   (!i j k. num_cmp pf PEqual i j = T ==> num_cmp pf PEqual j k = T ==>
            num_cmp pf PEqual i k = T) ==>
   !H d xs ys ys'. LIST_REL (\a a'. leaf_eq R pf a a' = SOME T) ys ys' ==>
   list_eq (eq_depth_r R pf H d) xs ys = list_eq (eq_depth_r R pf H d) xs ys'``),
 ("leaf_of_least", ``!R pf h cs e u v.
   (!p q. MEM p cs ==> MEM q cs ==> p <> q ==> cellcmp R pf h e p q <> SOME T) ==>
   din (\l. MEM l cs) u ==> din (\l. MEM l cs) v ==>
   eq_depth_r R pf h (SUC e) u v = SOME T ==> leaf_eq R pf u v = SOME T``),
 ("least_true_pointers", ``!R pf h cs d x y xs ys.
   closed_in h cs ==> MEM x cs ==> MEM y cs ==>
   oEL x h = SOME xs ==> oEL y h = SOME ys ==>
   cellcmp R pf h d x y = SOME T ==>
   (!d' p q. d' < d ==> MEM p cs ==> MEM q cs ==> p <> q ==>
     cellcmp R pf h d' p q <> SOME T) ==> list_eq (leaf_eq R pf) xs ys = SOME T``),
 ("agree_rd", ``!R pf x y X Y.
   (!i j. num_cmp pf PEqual i j = num_cmp pf PEqual j i) ==>
   list_eq (leaf_eq R pf) X Y = SOME T ==>
   LIST_REL (\a a'. leaf_eq R pf a a' = SOME T) (MAP (rd y x) Y) (MAP (rd y x) X)``),
 ("xy_true", ``!R pf X Y.
   (!i j. num_cmp pf PEqual i j = num_cmp pf PEqual j i) ==>
   list_eq (leaf_eq R pf) X Y = SOME T ==>
   !H d. list_eq (eq_depth_r R pf H (SUC d)) X Y = SOME T /\
         list_eq (eq_depth_r R pf H (SUC d)) Y X = SOME T``),
 ("fetch", ``!R pf h cs x y X Y.
   (!i j. num_cmp pf PEqual i j = num_cmp pf PEqual j i) ==>
   (!i j k. num_cmp pf PEqual i j = T ==> num_cmp pf PEqual j k = T ==>
            num_cmp pf PEqual i k = T) ==>
   closed_in h cs ==> MEM x cs ==> oEL x h = SOME X ==> oEL y h = SOME Y ==>
   list_eq (leaf_eq R pf) X Y = SOME T ==>
   !l. MEM l cs ==> ?A A'.
     oEL l h = SOME A /\ oEL (rl y x l) (surgery cs y x h) = SOME A' /\
     EVERY (din (\k. MEM k cs)) A /\
     (!H d zs. list_eq (eq_depth_r R pf H d) A' zs =
               list_eq (eq_depth_r R pf H d) (MAP (rd y x) A) zs) /\
     (!H d zs. list_eq (eq_depth_r R pf H d) zs A' =
               list_eq (eq_depth_r R pf H d) zs (MAP (rd y x) A))``),
("rl_merge", ``!(h:value list list) cs x y X.
  MEM x cs ==> x <> y ==> oEL x h = SOME X ==>
  !l1 l2. l1 <> l2 ==> rl y x l1 = rl y x l2 ==> (l1 = x /\ l2 = y) \/ (l1 = y /\ l2 = x)``),
("xy_some_true", ``!R P h X Y.
  (!a c. num_cmp P PEqual a c = num_cmp P PEqual c a) ==>
  list_eq (leaf_eq R P) X Y = SOME T ==>
  !d b. (list_eq (eq_depth_r R P h d) X Y = SOME b \/
         list_eq (eq_depth_r R P h d) Y X = SOME b) ==> b = T``),
("same_val", ``!R P h cs x y X Y.
  (!a c. num_cmp P PEqual a c = num_cmp P PEqual c a) ==>
  (!a c z. num_cmp P PEqual a c = T ==> num_cmp P PEqual c z = T ==> num_cmp P PEqual a z = T) ==>
  closed_in h cs ==> MEM x cs ==> x <> y ==>
  oEL x h = SOME X ==> oEL y h = SOME Y ==> list_eq (leaf_eq R P) X Y = SOME T ==>
  !d u v b. din (\l. MEM l cs) u ==> din (\l. MEM l cs) v ==>
    eq_depth_r R P h d u v = SOME b ==> eq_depth_r R P (surgery cs y x h) d (rd y x u) (rd y x v) = SOME b``),
("shifted_val", ``!R P h cs x y X Y.
  (!a c. num_cmp P PEqual a c = num_cmp P PEqual c a) ==>
  (!a c z. num_cmp P PEqual a c = T ==> num_cmp P PEqual c z = T ==> num_cmp P PEqual a z = T) ==>
  closed_in h cs ==> MEM x cs ==> x <> y ==>
  oEL x h = SOME X ==> oEL y h = SOME Y ==> list_eq (leaf_eq R P) X Y = SOME T ==>
  !d u v b. din (\l. MEM l cs) u ==> din (\l. MEM l cs) v ==>
    eq_depth_r R P (surgery cs y x h) d (rd y x u) (rd y x v) = SOME b ==> eq_depth_r R P h (SUC d) u v = SOME b``),
("same_cell", ``!R P h cs x y X Y.
  (!a c. num_cmp P PEqual a c = num_cmp P PEqual c a) ==>
  (!a c z. num_cmp P PEqual a c = T ==> num_cmp P PEqual c z = T ==> num_cmp P PEqual a z = T) ==>
  closed_in h cs ==> MEM x cs ==> x <> y ==>
  oEL x h = SOME X ==> oEL y h = SOME Y ==> list_eq (leaf_eq R P) X Y = SOME T ==>
  !d p q b. MEM p cs ==> MEM q cs ==> rl y x p <> rl y x q ==>
    cellcmp R P h d p q = SOME b ==> cellcmp R P (surgery cs y x h) d (rl y x p) (rl y x q) = SOME b``),
("shifted_cell", ``!R P h cs x y X Y.
  (!a c. num_cmp P PEqual a c = num_cmp P PEqual c a) ==>
  (!a c z. num_cmp P PEqual a c = T ==> num_cmp P PEqual c z = T ==> num_cmp P PEqual a z = T) ==>
  closed_in h cs ==> MEM x cs ==> x <> y ==>
  oEL x h = SOME X ==> oEL y h = SOME Y ==> list_eq (leaf_eq R P) X Y = SOME T ==>
  !d p q b. MEM p cs ==> MEM q cs ==> rl y x p <> rl y x q ==>
    cellcmp R P (surgery cs y x h) d (rl y x p) (rl y x q) = SOME b ==> cellcmp R P h (SUC d) p q = SOME b``),
("xy_cell", ``!R P h x y X Y.
  (!a c. num_cmp P PEqual a c = num_cmp P PEqual c a) ==>
  oEL x h = SOME X ==> oEL y h = SOME Y ==> list_eq (leaf_eq R P) X Y = SOME T ==>
  !d b. (cellcmp R P h d x y = SOME b \/ cellcmp R P h d y x = SOME b) ==> b = T``),
("xy_cell_1", ``!R P h x y X Y.
  (!a c. num_cmp P PEqual a c = num_cmp P PEqual c a) ==>
  oEL x h = SOME X ==> oEL y h = SOME Y ==> list_eq (leaf_eq R P) X Y = SOME T ==>
  !d. cellcmp R P h (SUC d) x y = SOME T /\ cellcmp R P h (SUC d) y x = SOME T``),
("rl_in", ``!cs x y. MEM x cs ==> x <> y ==>
    !p. MEM p cs ==> MEM (rl y x p) (FILTER (\l. l <> y) cs)``),
 ("step_settled_sec", ``!R P h cs x y X Y.
    (!a b. num_cmp P PEqual a b = num_cmp P PEqual b a) ==>
    (!a b c. num_cmp P PEqual a b = T ==> num_cmp P PEqual b c = T ==>
             num_cmp P PEqual a c = T) ==>
    closed_in h cs ==> MEM x cs ==> x <> y ==>
    oEL x h = SOME X ==> oEL y h = SOME Y ==>
    buriKLValue$list_eq (leaf_eq R P) X Y = SOME T ==>
    !n. (!p q. MEM p (FILTER (\l. l <> y) cs) ==>
                MEM q (FILTER (\l. l <> y) cs) ==> p <> q ==>
                settled R P (surgery cs y x h) n p q) ==>
    !p q. MEM p cs ==> MEM q cs ==> p <> q ==> settled R P h (SUC n) p q``),
 ("least_agree", ``!R P h cs d x y.
    closed_in h cs ==> least_true R P h cs d x y ==>
    ?X Y. oEL x h = SOME X /\ oEL y h = SOME Y /\
          buriKLValue$list_eq (leaf_eq R P) X Y = SOME T``),
 ("same_budget_sim", ``!R P h cs d0 x y.
    num_per P ==> closed_in h cs ==> least_true R P h cs d0 x y ==>
    !d p q b. MEM p cs ==> MEM q cs ==> rl y x p <> rl y x q ==>
      cellcmp R P h d p q = SOME b ==>
      cellcmp R P (surgery cs y x h) d (rl y x p) (rl y x q) = SOME b``),
 ("shifted_sim", ``!R P h cs d0 x y.
    num_per P ==> closed_in h cs ==> least_true R P h cs d0 x y ==>
    !d p q b. MEM p cs ==> MEM q cs ==> rl y x p <> rl y x q ==>
      cellcmp R P (surgery cs y x h) d (rl y x p) (rl y x q) = SOME b ==>
      cellcmp R P h (SUC d) p q = SOME b``),
 ("xy_answers_true", ``!R P h cs d0 x y.
    num_per P ==> closed_in h cs ==> least_true R P h cs d0 x y ==>
    !d b. (cellcmp R P h d x y = SOME b \/ cellcmp R P h d y x = SOME b) ==>
          b = T``),
 ("xy_true_from_1", ``!R P h cs d0 x y.
    num_per P ==> closed_in h cs ==> least_true R P h cs d0 x y ==>
    !d. cellcmp R P h (SUC d) x y = SOME T /\ cellcmp R P h (SUC d) y x = SOME T``),
 ("step_settled", ``!R P h cs d0 x y n.
    num_per P ==> closed_in h cs ==> least_true R P h cs d0 x y ==>
    (!p q. MEM p (FILTER (\l. l <> y) cs) ==>
           MEM q (FILTER (\l. l <> y) cs) ==> p <> q ==>
           settled R P (surgery cs y x h) n p q) ==>
    !p q. MEM p cs ==> MEM q cs ==> p <> q ==> settled R P h (SUC n) p q``),
("least_nat", ``!(f:num -> bool) n. (f n = T) ==>
   ?m. (f m = T) /\ (!k. k < m ==> (f k = F))``),
 ("least_true_exists", ``!R P h cs d p q.
   MEM p cs ==> MEM q cs ==> p <> q ==> cellcmp R P h d p q = SOME T ==>
   ?d0 x y. least_true R P h cs d0 x y``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitEqBudgetStep.JitEqBudgetStep." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEqBudgetStep.JitEqBudgetStep." goals;
val _ = export_theory();
