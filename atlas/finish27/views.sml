(* A materialized view can only be based on a bound variable followed
   by zero or more projections. Each projection has a concrete pair. *)
val (chainRules27,chainInd27,chainCases27)=Hol_reln
 ‘(∀r i v. ALOOKUP (r:envK) i=SOME v ⇒ chain27 r (Sym i) v) ∧
  (∀r b x y. chain27 r b (Cell x y) ⇒ chain27 r (Cell (Sym 19) (Cell b Nil)) x) ∧
  (∀r b x y. chain27 r b (Cell x y) ⇒ chain27 r (Cell (Sym 20) (Cell b Nil)) y)’;
val chainScan27=prove(
 “∀r b v. chain27 r b v ⇒ scan F b []”,
 ho_match_mp_tac chainInd27 >> rpt strip_tac >> simp [scan_atom] >>
 irule scan_compound >> simp [] >> metis_tac [scan_nil,scan_cons,APPEND_NIL]);
val fact27=Define ‘fact27 r z y ⇔
 (∀a t. y=Cell (Sym 8) (Cell a t) ⇒ z=SOME a) ∧
 (∀t. y=Cell (Sym 38) t ⇒ ∃p q b u v. t=Cell (shapeD p q) (Cell b Nil) ∧
   z=SOME (Cell u v) ∧ chain27 r b (Cell u v) ∧ holds p u ∧ holds q v)’;
val material27=prove(
 “∀n p b y r v. run onlineV3 n ^mat [p;b] unused=ret y ∧ holds p v ∧ chain27 r b v ⇒
   (y=b ∨ y=quoteD v ∨ y=enc [Sym 38;p;b]) ∧ fact27 r (SOME v) y”,
 inv27 >> rpt gen_tac >> inv "material" >>
 qpat_x_assum ‘holds _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [holds_cases]) >>
 gvs [quoteD_def,shapeD_def,enc_def,fact27] >>
 qpat_x_assum ‘chain27 _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [chainCases27]) >>
 gvs []);
val callProject27=prove(
 “∀n i p q b y. run onlineV3 n ^prj [i;enc [Sym 38;shapeD p q;b];Cell (enc [Sym 38;shapeD p q;b]) Nil] unused=ret y ⇒
   (i=Sym 37 ⇒ y=quoteD (Sym 1)) ∧
   (i=Sym 19 ⇒ ∃m. run onlineV3 m ^mat [p;enc [i;b]] unused=ret y) ∧
   (i=Sym 20 ⇒ ∃m. run onlineV3 m ^mat [q;enc [i;b]] unused=ret y)”,
 inv27 >> rpt gen_tac >> simp [enc_def,shapeD_def] >> inv "project" >> simp [quoteD_def] >> metis_tac []);
val project27=prove(
 “∀n i t y r z. run onlineV3 n ^prim [i;Cell (Cell (Sym 38) t) Nil] unused=ret y ∧
    MEM i [Sym 19;Sym 20;Sym 37] ∧ fact27 r z (Cell (Sym 38) t) ⇒
    ∃opn. (∀a. makeO i a=Prim opn a) ∧
      ∃u. z=SOME u ∧ fact27 r (computeE opn [u]) y ∧
       ((∃w. y=quoteD w) ∨ ∃pat b. t=Cell pat (Cell b Nil) ∧
           (y=enc [i;b] ∨ ∃p. y=enc [Sym 38;p;enc [i;b]]))”,
 inv27 >> rpt gen_tac >> inv "primitive" >>
 qpat_x_assum ‘fact27 _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [fact27]) >>
 gvs [makeO_def] >> simp [computeE_def,stepK_def,headD_def,tailD_def,pairD_def,liftK_def,ret_def] >>
 drule (REWRITE_RULE [enc_def] callProject27) >> simp [enc_def] >> strip_tac >>
 TRY (gvs [quoteD_def,fact27] >> NO_TAC) >>
 drule material27 >> simp [enc_def] >> metis_tac [chainRules27]);
val arguments27=Define ‘
 (arguments27 l r (Lit z) y ⇔ z=Nil ∧ y=Nil) ∧
 (arguments27 l r (More a b) y ⇔ ∃x xs. y=Cell x xs ∧ fact27 r (probeE l a) x ∧ arguments27 l r b xs) ∧
 (arguments27 l r other y ⇔ F)’;
val unaryFact27=prove(
 “run onlineV3 n ^prim [i;Cell x Nil] unused=ret y ∧
   MEM i [Sym 19;Sym 20;Sym 23;Sym 37;Sym 58] ∧ fact27 r (probeE l a) x ⇒
   fact27 r (probeE l (makeO i (More a (Lit Nil)))) y”,
 strip_tac >> drule unCase27 >> strip_tac >| [
 (gvs [fact27]),
 (gvs [] >> drule project27 >> simp [] >> disch_then (qspecl_then [‘r’,‘probeE l a’] mp_tac) >>
     simp [] >> strip_tac >> gvs [probeE_def,argsK_def])
, gvs [] >> drule oneValue27 >> simp [] >> strip_tac >>
 fs [fact27,probeE_def,argsK_def,quoteD_def]]);
val binaryFact27=prove(
 “run onlineV3 n ^prim [i;Cell x (Cell z Nil)] unused=ret y ∧
   MEM i [Sym 7;Sym 16;Sym 17;Sym 29;Sym 62;Sym 63;Sym 126;Sym 134] ∧
   fact27 r (probeE l a) x ∧ fact27 r (probeE l b) z ⇒
   fact27 r (probeE l (makeO i (More a (More b (Lit Nil))))) y”,
 strip_tac >> drule binCase27 >> strip_tac
 >- gvs [fact27] >- gvs [] >>
 gvs [] >> drule twoValue27 >> simp [] >> strip_tac >>
 fs [fact27,probeE_def,argsK_def,quoteD_def]);
val visibleProbe27=prove(
 “∀a. visibleJ a l s ⇒ probeE l a=probeE s a”,
 Induct >> simp [visibleJ_def,used_def,probeE_def] >> rpt strip_tac >>
 rpt (first_x_assum (fn th => if is_imp (concl th) then
   (SUBGOAL_THEN (rand(rator(concl th))) (fn w => assume_tac (MP th w)) >- metis_tac []) else NO_TAC)) >> simp []);
val chainBound27=prove(
 “∀r b v. chain27 r b v ⇒ ∀lab dest outer.
   visibleJ (readO T lab NodeO dest outer b) t r ⇒
   inferBoundK t (readO T lab NodeO dest outer b)=ExactV v”,
 ho_match_mp_tac chainInd27 >> rpt strip_tac >>
 fs [visibleJ_def] >> rpt (CHANGED_TAC (fs [Once readO_def,makeO_def])) >>
 fs [used_def,inferBoundK_def] >> res_tac >> simp [componentK_def]);
