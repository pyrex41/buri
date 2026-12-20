open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKRefTheory buriJitEqBudgetTheory rich_listTheory;
val _ = new_theory "buriJitEqBudgetWalk";
val _ = numLib.prefer_num();

Definition data_ptrs_def:
 (data_ptrs (VCons a b) = data_ptrs a ++ data_ptrs b) /\
 (data_ptrs (VVec l) = [l]) /\
 (data_ptrs v = [])
End

Definition closed_in_def:
 closed_in h indices <=>
   !p xs. MEM p indices ==> (p < LENGTH h /\ EL p h = xs) ==>
     !l. MEM l (FLAT (MAP data_ptrs xs)) ==> MEM l indices
End

Definition no_true_pairs_def:
 no_true_pairs R pf h indices <=>
   !d p q. MEM p indices ==> MEM q indices ==> p <> q ==>
     cellcmp R pf h d p q <> SOME T
End

Definition ltl_def:
 (ltl [] [] = F) /\
 (ltl [] (k::s) = T) /\
 (ltl (k::s) [] = F) /\
 (ltl ((k:num)::s) (j::r) = (k < j \/ (k = j /\ ltl s r)))
End

Definition maxl_def:
 (maxl [] = []) /\
 (maxl (t::ts) = if ltl (maxl ts) t then t else maxl ts)
End

Definition ncls_aux_def:
 (ncls_aux (e:num -> num -> bool) seen [] = 0) /\
 (ncls_aux e seen (x::xs) =
    (if EXISTS (\s. e s x) seen then 0 else 1) + ncls_aux e (x::seen) xs)
End

Definition faithful_def:
 faithful e e' (xs:num list) <=>
   !a b. MEM a xs ==> MEM b xs ==> e a b ==> e' a b
End

Datatype:
 tok = TCons | TEnd | TLeaf value
End

Definition vtoks_def:
 (vtoks (VCons a b) = TCons :: (vtoks a ++ vtoks b)) /\
 (vtoks v = [TLeaf v])
End

Definition ctoks_def:
 ctoks xs = FLAT (MAP vtoks xs) ++ [TEnd]
End

Definition tk_def:
 tk s i = if i < LENGTH s then EL i s else TEnd
End

Datatype:
 ev = EAgree | EStop (bool option) | EPtr num num
End

Definition leafr_def:
 leafr R pf a b = eq_depth_r R pf [] 1 a b
End

Definition lev_def:
 lev R pf a b =
   case (a,b) of
     (VCons _ _,_) => EStop (SOME F)
   | (_,VCons _ _) => EStop (SOME F)
   | (VVec i,VVec j) => if i = j then EAgree else EPtr i j
   | _ => (case leafr R pf a b of SOME T => EAgree | r => EStop r)
End

Definition tev_def:
 tev R pf x y =
   case (x,y) of
     (TCons,TCons) => EAgree
   | (TEnd,TEnd) => EAgree
   | (TLeaf a,TLeaf b) => lev R pf a b
   | _ => EStop (SOME F)
End

Definition agreeb_def:
 agreeb R pf x y = (tev R pf x y = EAgree)
End

Definition ctk_def:
 ctk h u = if u < LENGTH h then ctoks (EL u h) else []
End

Definition lag_def:
 lag (R:port_rules) pf a b =
   case (a,b) of
     (VNum x,VNum y) => num_cmp pf PEqual x y
   | (VSym x,VSym y) => (x = y)
   | (VStr x,VStr y) => (x = y)
   | (VBool x,VBool y) => (x = y)
   | (VNil,VNil) => T
   | (VStream x,VStream y) => (x = y)
   | (VVec x,VVec y) => (x = y)
   | (VLam _ _ r1,VLam _ _ r2) =>
       R.object_identity /\ (?i. closure_id r1 = SOME i /\ closure_id r2 = SOME i)
   | (VFrozen _ r1,VFrozen _ r2) =>
       R.object_identity /\ (?i. closure_id r1 = SOME i /\ closure_id r2 = SOME i)
   | _ => F
End

Definition shift_def:
 shift (opt:(num # ev) option) =
   case opt of SOME (j,e) => SOME (SUC j,e) | NONE => NONE
End

Definition fstopR_def:
 (fstopR R pf [] = NONE) /\
 (fstopR R pf (t::ts) =
   case tev R pf TEnd t of EAgree => shift (fstopR R pf ts) | e => SOME (0,e))
End

Definition fstop_def:
 (fstop R pf [] s2 = fstopR R pf s2) /\
 (fstop R pf (t1::ts) s2 =
   case tev R pf t1 (tk s2 0) of
     EAgree => shift (fstop R pf ts (DROP 1 s2))
   | e => SOME (0,e))
End

Definition stop_spec_def:
 stop_spec R pf s1 s2 opt =
   case opt of
     NONE => (!i. agreeb R pf (tk s1 i) (tk s2 i))
   | SOME (j,e) =>
       (!i. i < j ==> agreeb R pf (tk s1 i) (tk s2 i)) /\
       tev R pf (tk s1 j) (tk s2 j) = e /\ e <> EAgree
End

Definition res_def:
 res R pf h d e =
   case e of
     EAgree => SOME T
   | EStop r => r
   | EPtr a b => cellcmp R pf h d a b
End

Definition resk_def:
 resk R pf h d (opt:(num # ev) option) =
   case opt of NONE => SOME T | SOME (_,e) => res R pf h d e
End

Definition NT_def:
 NT R pf h d A B =
   !l1 l2. MEM l1 A /\ MEM l2 B /\ l1 <> l2 ==>
     cellcmp R pf h d l1 l2 <> SOME T
End

Definition notcons_def:
 notcons v = case v of VCons _ _ => F | _ => T
End

Inductive walk:
 (!R pf h Sc u v k r.
   u <> v /\ MEM u Sc /\ MEM v Sc /\
   fstop R pf (ctk h u) (ctk h v) = SOME (k,EStop r) ==>
   walk R pf h Sc [(u,v)]) /\
 (!R pf h Sc u v k a b W.
   u <> v /\ MEM u Sc /\ MEM v Sc /\
   fstop R pf (ctk h u) (ctk h v) = SOME (k,EPtr a b) /\
   walk R pf h Sc ((a,b)::W) ==>
   walk R pf h Sc ((u,v)::(a,b)::W))
End

Definition agree_upto_def:
 agree_upto R pf s1 s2 k =
   EVERY (\i. agreeb R pf (tk s1 i) (tk s2 i)) (GENLIST I k)
End

Definition ptrb_def:
 ptrb (g:num -> num -> bool) x y =
   case (x,y) of
     (TLeaf (VVec a),TLeaf (VVec b)) => g a b
   | _ => F
End

Definition gt_def:
 (gt R pf h [] u v = T) /\
 (gt R pf h (k::ts) u v =
   (agree_upto R pf (ctk h u) (ctk h v) k /\
    (agreeb R pf (tk (ctk h u) k) (tk (ctk h v) k) \/
     ptrb (gt R pf h ts) (tk (ctk h u) k) (tk (ctk h v) k))))
End

Definition E_def:
 E R pf h ts u v = (u = v \/ gt R pf h ts u v)
End

Definition stopidx_def:
 stopidx R pf h u v =
   case fstop R pf (ctk h u) (ctk h v) of SOME (k,_) => k | NONE => 0
End

Definition path_def:
 (path R pf h [] = []) /\
 (path R pf h ((u,v)::ws) = stopidx R pf h u v :: path R pf h ws)
End

Definition thrs_def:
 (thrs R pf h [] = []) /\
 (thrs R pf h (w::ws) = path R pf h (w::ws) :: thrs R pf h ws)
End

Definition witness_def:
 witness R pf h Sc ts <=>
   ts <> [] /\ ?x y. MEM x Sc /\ MEM y Sc /\ ~E R pf h ts x y /\
     (!us. ltl us ts ==> E R pf h us x y)
End

Definition S5_def:
 S5 = ([0;1;2;3;4]:num list)
End

Definition nxt_def:
 nxt (p:num) = if p = 0 then 3 else if p = 1 then 2 else
               if p = 2 then 4 else if p = 3 then 0 else 1
End

Definition lab_def:
 lab (p:num) = if p = 0 then 0 else if p = 1 \/ p = 2 then 1 else 2
End

Definition walk_bound_no_trans_statement_def:
 walk_bound_no_trans_statement <=>
   !R pf h indices.
     (!x y. num_cmp pf PEqual x y = num_cmp pf PEqual y x) ==>
     closed_in h indices ==> no_true_pairs R pf h indices ==>
     !d p q b. p <> q ==> MEM p indices ==> MEM q indices ==>
       cellcmp R pf h d p q = SOME b ==>
       cellcmp R pf h (LENGTH indices) p q = SOME b
End

val goals = [
("cellcmp_mono", ``
   !R P h d d' p q y. d <= d' ==>
     cellcmp R P h d p q = SOME y ==> cellcmp R P h d' p q = SOME y``),
 ("ltl_irrefl", ``!t. ltl t t = F``),
 ("ltl_cons", ``
   !k s k' s'. ltl (k::s) (k'::s') = T <=>
     k < k' \/ (k = k' /\ ltl s s' = T)``),
 ("ltl_trans", ``
   !t1 t2 t3. ltl t1 t2 = T ==> ltl t2 t3 = T ==> ltl t1 t3 = T``),
 ("ltl_total", ``
   !t t'. t <> t' ==> ltl t t' = T \/ ltl t' t = T``),
 ("ltl_nil_l", ``!t. t <> [] ==> ltl [] t = T``),
 ("maxl_ge", ``
   !ts t. MEM t ts ==> t = maxl ts \/ ltl t (maxl ts) = T``),
 ("maxl_in", ``!ts. ts <> [] ==> MEM (maxl ts) ts``),
("ncls_le", ``!e xs seen. ncls_aux e seen xs <= LENGTH xs``),
 ("ncls_pos", ``!e x xs. 1 <= ncls_aux e [] (x::xs)``),
 ("existsb_sub", ``!e e':num -> num -> bool.
   (!a b. e' a b ==> e a b) ==>
   !seen x. EXISTS (\s. e' s x) seen ==> EXISTS (\s. e s x) seen``),
 ("ncls_mono", ``!e e':num -> num -> bool.
   (!a b. e' a b ==> e a b) ==>
   !xs seen. ncls_aux e seen xs <= ncls_aux e' seen xs``),
 ("faithful_cons", ``!e e':num -> num -> bool.
   (!a b. e' a b ==> e a b) ==>
   (!a b. e a b ==> e b a) ==>
   (!a b c. e a b ==> e b c ==> e a c) ==>
   (!a. e' a a) ==>
   (!a b. e' a b ==> e' b a) ==>
   (!a b c. e' a b ==> e' b c ==> e' a c) ==>
   !seen x. faithful e e' seen ==>
     (EXISTS (\s. e s x) seen ==> EXISTS (\s. e' s x) seen) ==>
     faithful e e' (x::seen)``),
 ("ncls_faithful", ``!e e':num -> num -> bool.
   (!a b. e' a b ==> e a b) ==>
   (!a b. e a b ==> e b a) ==>
   (!a b c. e a b ==> e b c ==> e a c) ==>
   (!a. e' a a) ==>
   (!a b. e' a b ==> e' b a) ==>
   (!a b c. e' a b ==> e' b c ==> e' a c) ==>
   !xs seen. faithful e e' seen ==> ncls_aux e seen xs = ncls_aux e' seen xs ==>
     faithful e e' (seen ++ xs)``),
 ("ncls_strict", ``!e e':num -> num -> bool.
   (!a b. e' a b ==> e a b) ==>
   (!a b. e a b ==> e b a) ==>
   (!a b c. e a b ==> e b c ==> e a c) ==>
   (!a. e' a a) ==>
   (!a b. e' a b ==> e' b a) ==>
   (!a b c. e' a b ==> e' b c ==> e' a c) ==>
   !sc x y. MEM x sc ==> MEM y sc ==> e x y ==> ~e' x y ==>
     ncls_aux e [] sc < ncls_aux e' [] sc``),
 ("lev_agree", ``!R P a b. (lev R P a b = EAgree) <=> lag R P a b``),
 ("lag_sym", ``!R P. (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
   !a b. lag R P a b ==> lag R P b a``),
 ("lag_trans", ``!R P. (!x y z. num_cmp P PEqual x y ==> num_cmp P PEqual y z ==> num_cmp P PEqual x z) ==>
   !a b c. lag R P a b ==> lag R P b c ==> lag R P a c``),
 ("agree_leaf", ``!R P a b. agreeb R P (TLeaf a) (TLeaf b) <=> lag R P a b``),
 ("agree_sym", ``!R P. (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
   !x y. agreeb R P x y ==> agreeb R P y x``),
("agree_trans", ``!R P.
   (!x y z. num_cmp P PEqual x y ==> num_cmp P PEqual y z ==> num_cmp P PEqual x z) ==>
   !x y z. agreeb R P x y ==> agreeb R P y z ==> agreeb R P x z``),
 ("agree_vec", ``!R P x l. agreeb R P x (TLeaf (VVec l)) ==> x = TLeaf (VVec l)``),
 ("tev_ptr", ``!R P x y a b. tev R P x y = EPtr a b ==>
   x = TLeaf (VVec a) /\ y = TLeaf (VVec b) /\ a <> b``),
 ("tev_vec", ``!R P a b. tev R P (TLeaf (VVec a)) (TLeaf (VVec b)) =
   (if a = b then EAgree else EPtr a b)``),
 ("tk_nil", ``!i. tk [] i = TEnd``),
 ("tk_tl", ``!s i. tk s (SUC i) = tk (DROP 1 s) i``),
 ("tk_hd", ``!s. tk s 0 = (case s of [] => TEnd | token::tailtokens => token)``),
 ("stop_spec_cons", ``!R P s1 s2 t1 t2.
   tk s1 0 = t1 ==> tk s2 0 = t2 ==>
   !opt. stop_spec R P (DROP 1 s1) (DROP 1 s2) opt ==>
   stop_spec R P s1 s2 (case tev R P t1 t2 of EAgree => shift opt | e => SOME (0,e))``),
("fstopR_spec", “!R P s. stop_spec R P [] s (fstopR R P s)”),
 ("fstop_spec", “!R P s1 s2. stop_spec R P s1 s2 (fstop R P s1 s2)”),
 ("resk_cons", “!R P h d t1 s1 t2 s2.
   resk R P h d (fstop R P (t1::s1) (t2::s2)) =
   (case tev R P t1 t2 of EAgree => resk R P h d (fstop R P s1 s2)
    | e => res R P h d e)”),
 ("NT_app_l", “!R P h d A1 A2 B. NT R P h d (A1 ++ A2) B ==>
   NT R P h d A1 B /\ NT R P h d A2 B”),
 ("NT_app_r", “!R P h d A B1 B2. NT R P h d A (B1 ++ B2) ==>
   NT R P h d A B1 /\ NT R P h d A B2”),
 ("vtoks_leaf", “!v. notcons v ==> vtoks v = [TLeaf v]”),
 ("eq_leaf", “!R P h d a b. notcons a ==> notcons b ==>
   (!l1 l2. a = VVec l1 ==> b = VVec l2 ==> F) ==>
   eq_depth_r R P h (SUC d) a b = leafr R P a b /\
   lev R P a b = (case leafr R P a b of SOME T => EAgree | r => EStop r)”),
 ("link_leaf", “!R P h d a b s1 s2. notcons a ==> notcons b ==>
   NT R P h d (data_ptrs a) (data_ptrs b) ==>
   resk R P h d (fstop R P (TLeaf a::s1) (TLeaf b::s2)) =
   (case eq_depth_r R P h (SUC d) a b of
      SOME T => resk R P h d (fstop R P s1 s2) | r => r)”),
 ("link_v", “!R P h d a b s1 s2.
   NT R P h d (data_ptrs a) (data_ptrs b) ==>
   resk R P h d (fstop R P (vtoks a ++ s1) (vtoks b ++ s2)) =
   (case eq_depth_r R P h (SUC d) a b of
      SOME T => resk R P h d (fstop R P s1 s2) | r => r)”),
 ("vtoks_head", “!R P v. ?t r. vtoks v = t::r /\
   tev R P TEnd t = EStop (SOME F) /\ tev R P t TEnd = EStop (SOME F)”),
 ("link_c", “!R P h d xs ys.
   NT R P h d (FLAT (MAP data_ptrs xs)) (FLAT (MAP data_ptrs ys)) ==>
   resk R P h d (fstop R P (ctoks xs) (ctoks ys)) =
   buriKLValue$list_eq (eq_depth_r R P h (SUC d)) xs ys”),
 ("link_cell", “!R P h d u v xs ys.
   oEL u h = SOME xs ==> oEL v h = SOME ys ==>
   NT R P h d (FLAT (MAP data_ptrs xs)) (FLAT (MAP data_ptrs ys)) ==>
   cellcmp R P h (SUC d) u v = resk R P h d (fstop R P (ctk h u) (ctk h v))”),
("tk_in", ``!s k v. tk s k = TLeaf v ==> MEM (TLeaf v) s``),
 ("vtoks_ptr", ``!v l. MEM (TLeaf (VVec l)) (vtoks v) ==> MEM l (data_ptrs v)``),
 ("ctoks_ptr", ``!xs l. MEM (TLeaf (VVec l)) (ctoks xs) ==>
   MEM l (FLAT (MAP data_ptrs xs))``),
 ("NT_of", ``!R P h Sc. closed_in h Sc ==> no_true_pairs R P h Sc ==>
   !d u v xs ys. MEM u Sc ==> MEM v Sc ==> oEL u h = SOME xs ==> oEL v h = SOME ys ==>
     NT R P h d (FLAT (MAP data_ptrs xs)) (FLAT (MAP data_ptrs ys))``),
 ("ptr_in_S", ``!h Sc. closed_in h Sc ==>
   !u xs k a. MEM u Sc ==> oEL u h = SOME xs ==> tk (ctk h u) k = TLeaf (VVec a) ==>
     MEM a Sc``),
 ("cellcmp_some_cells", ``!R P h d u v y. cellcmp R P h d u v = SOME y ==>
   ?xs ys. oEL u h = SOME xs /\ oEL v h = SOME ys``),
 ("walk_of_answer", ``!R P h Sc. closed_in h Sc ==> no_true_pairs R P h Sc ==>
   !d u v b. u <> v ==> MEM u Sc ==> MEM v Sc ==> cellcmp R P h d u v = SOME b ==>
     ?ws. walk R P h Sc ((u,v)::ws) /\ cellcmp R P h (SUC (LENGTH ws)) u v = SOME b``),
 ("agree_upto_iff", ``!R P s1 s2 k. agree_upto R P s1 s2 k = T <=>
   (!i. i < k ==> agreeb R P (tk s1 i) (tk s2 i) = T)``),
("gt_cons", ``!R P h k t u v.
    gt R P h (k::t) u v <=>
    (!i. i < k ==> agreeb R P (tk (ctk h u) i) (tk (ctk h v) i)) /\
    (agreeb R P (tk (ctk h u) k) (tk (ctk h v) k) \/
     ptrb (gt R P h t) (tk (ctk h u) k) (tk (ctk h v) k))``),
  ("ptrb_sym", ``!g x y. (!a b. g a b ==> g b a) ==> ptrb g x y ==> ptrb g y x``),
  ("gt_sym", ``!R P h.
    (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
    !t u v. gt R P h t u v ==> gt R P h t v u``),
  ("ptrb_shape", ``!g x y. ptrb g x y ==>
    ?a b. x = TLeaf (VVec a) /\ y = TLeaf (VVec b) /\ g a b``),
  ("gt_trans", ``!R P h.
    (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
    (!x y z. num_cmp P PEqual x y ==> num_cmp P PEqual y z ==> num_cmp P PEqual x z) ==>
    !t u v w. gt R P h t u v ==> gt R P h t v w ==> gt R P h t u w``),
  ("gt_mono", ``!R P h t t' u v. ltl t t' ==> gt R P h t' u v ==> gt R P h t u v``),
  ("E_nil", ``!R P h u v. E R P h [] u v``),
  ("E_refl", ``!R P h t u. E R P h t u u``),
  ("E_sym", ``!R P h.
    (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
    !t u v. E R P h t u v ==> E R P h t v u``),
  ("E_trans", ``!R P h.
    (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
    (!x y z. num_cmp P PEqual x y ==> num_cmp P PEqual y z ==> num_cmp P PEqual x z) ==>
    !t u v w. E R P h t u v ==> E R P h t v w ==> E R P h t u w``),
  ("E_mono", ``!R P h t t' u v. ltl t t' ==> E R P h t' u v ==> E R P h t u v``),
  ("walk_witness", ``!R P h Sc W. walk R P h Sc W ==>
    !u v W'. W = (u,v)::W' ==>
    MEM u Sc /\ MEM v Sc /\ ~E R P h (path R P h W) u v /\
    (!t'. ltl t' (path R P h W) ==> E R P h t' u v)``),
("walk_tail", ``!R P h Sc p W. walk R P h Sc (p::W) ==> W = [] \/ walk R P h Sc W``),
 ("thrs_witness", ``!R P h Sc W. walk R P h Sc W ==>
   !t. MEM t (thrs R P h W) ==> witness R P h Sc t``),
 ("path_length", ``!R P h W. LENGTH (path R P h W) = LENGTH W``),
 ("thrs_length", ``!R P h W. LENGTH (thrs R P h W) = LENGTH W``),
 ("thrs_short", ``!R P h W t. MEM t (thrs R P h W) ==> LENGTH t <= LENGTH W``),
 ("thrs_nodup", ``!R P h W. ALL_DISTINCT (thrs R P h W)``),
 ("count_thresholds", ``!R P h.
   (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
   (!x y z. num_cmp P PEqual x y ==> num_cmp P PEqual y z ==> num_cmp P PEqual x z) ==>
   !Sc. closed_in h Sc ==> no_true_pairs R P h Sc ==> Sc <> [] ==>
   !n ts. LENGTH ts = n ==> ALL_DISTINCT ts ==>
   (!t. MEM t ts ==> witness R P h Sc t) ==>
   n + 1 <= ncls_aux (E R P h (maxl ts)) [] Sc``),
 ("walk_bound_sec", ``!R P h.
   (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
   (!x y z. num_cmp P PEqual x y ==> num_cmp P PEqual y z ==> num_cmp P PEqual x z) ==>
   !Sc. closed_in h Sc ==> no_true_pairs R P h Sc ==>
   !d p q b. p <> q ==> MEM p Sc ==> MEM q Sc ==> cellcmp R P h d p q = SOME b ==>
   cellcmp R P h (PRE (LENGTH Sc)) p q = SOME b``),
("walk_bound_pred", ``
   !R P h S.
     (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
     (!x y z. num_cmp P PEqual x y = T ==> num_cmp P PEqual y z = T ==>
       num_cmp P PEqual x z = T) ==>
     closed_in h S ==> no_true_pairs R P h S ==>
     !d p q b. p <> q ==> MEM p S ==> MEM q S ==> cellcmp R P h d p q = SOME b ==>
       cellcmp R P h (PRE (LENGTH S)) p q = SOME b``),
 ("walk_bound", ``
   !R P h S.
     (!x y. num_cmp P PEqual x y = num_cmp P PEqual y x) ==>
     (!x y z. num_cmp P PEqual x y = T ==> num_cmp P PEqual y z = T ==>
       num_cmp P PEqual x z = T) ==>
     closed_in h S ==> no_true_pairs R P h S ==>
     !d p q b. p <> q ==> MEM p S ==> MEM q S ==> cellcmp R P h d p q = SOME b ==>
       cellcmp R P h (LENGTH S) p q = SOME b``),
 ("h5_closed", ``closed_in h5 S5``),
 ("cell_step", ``
   !R P h l1 n1 l2 n2 d.
     buriKLValue$list_eq (eq_depth_r R P h (SUC d)) (cell l1 n1) (cell l2 n2) =
     if num_cmp P PEqual (NFloat l1) (NFloat l2)
     then (if n1 = n2 then SOME T else cellcmp R P h d n1 n2) else SOME F``),
 ("in_S5", ``!p. MEM p S5 ==> p = 0 \/ p = 1 \/ p = 2 \/ p = 3 \/ p = 4``),
 ("h5_cell", ``
   !R d p. MEM p S5 ==> !q. MEM q S5 ==>
     cellcmp R tol h5 (SUC d) p q =
       buriKLValue$list_eq (eq_depth_r R tol h5 (SUC d))
         (cell (lab p) (nxt p)) (cell (lab q) (nxt q))``),
 ("nxt_S5", ``!p. MEM p S5 ==> MEM (nxt p) S5``),
 ("nxt_inj", ``!p q. MEM p S5 ==> MEM q S5 ==> p <> q ==> nxt p <> nxt q``),
 ("h5_no_true", ``!R. no_true_pairs R tol h5 S5``),
 ("walk_bound_needs_trans", ``~walk_bound_no_trans_statement``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitEqBudgetWalk.JitEqBudgetWalk." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEqBudgetWalk.JitEqBudgetWalk." goals;
val _ = export_theory();
