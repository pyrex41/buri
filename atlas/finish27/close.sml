val quoteLower27=prove(
 “proofK k F e (formalsE xs) (enc ps) h path (quoteD w) c (opH (quoteD w) P) ∧ scopedI ds xs e ⇒
   lowerK k xs ps F (quoteD w) (readO F (λx. 0) NodeO path env e) (Lit w) (opH (quoteD w) P)”,
 strip_tac >> irule lowerK_fold >> simp [scopeJ_def] >> rpt strip_tac >>
 drule_all (Q.INST [‘env’|->‘env’] nodeFacts27) >>
 simp [fact27,quoteD_def] >> metis_tac [visibleProbe27]);
val viewForm27=prove(
 “proofK k F e (formalsE xs) (enc ps) h path (enc [Sym 38;pat;base]) c P ∧ scopedI ds xs e ⇒
   opformK xs ps (readO F (λx. 0) NodeO path env e) (readO T lab NodeO dest outer (enc [Sym 38;pat;base])) (enc [Sym 38;pat;base])”,
 simp [opformK_def,enc_def,scopeJ_def] >> dec >> rpt strip_tac >>
 drule_all (Q.INST [‘env’|->‘env’] nodeFacts27) >> disch_then (qspec_then ‘env’ mp_tac) >> simp [fact27] >> strip_tac >>
 drule chainBound27 >> disch_then (qspecl_then [‘t’,‘lab’,‘dest’,‘outer’] mp_tac) >>
 simp [] >> strip_tac >> gvs [satC_def,holds_pair]);
val viewReach27=prove(
 “fact27 r z (Cell (Sym 38) t) ∧ reachL k F y ⇒ reachL k T (Cell (Cell (Sym 38) t) Nil)”,
 simp [fact27,reachL_def] >> strip_tac >> qexistsl_tac [‘rs'’,‘[]’] >>
 simp [] >> metis_tac [chainScan27,scan_view,scan_cons,scan_nil,APPEND_NIL]);
val justify27=prove(
 “proofK k T args (formalsE xs) (enc ps) h path raw c P ∧ acalls ^prim [i;raw] y ⇒
   i ≠ Sym 8 ∧ i ≠ Sym 167 ∧ i ≠ Sym 43 ∧ i ≠ Sym 15 ∧ i ≠ Sym 5 ∧
   scopedI ds xs (Cell i args) ⇒
   proofK k F (Cell i args) (formalsE xs) (enc ps) h path y (Cell i c) (opH y P) ∧ scopedI ds xs (Cell i args)”,
 strip_tac >> strip_tac >> simp [] >> irule proofK_prim >> simp [] >> metis_tac []);
val viewShapes27=prove(
 “proofK k T (Cell a Nil) (formalsE xs) (enc ps) h path (Cell (Cell (Sym 38) t) Nil) c P ∧
   scopedI ds xs a ∧ LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧
   reachL k F y ∧ run onlineV3 n ^prim [i;Cell (Cell (Sym 38) t) Nil] unused=ret y ⇒
   MEM i [Sym 19;Sym 20;Sym 37] ⇒
   reachL k T (Cell (Cell (Sym 38) t) Nil) ∧
   ((∃w. y=quoteD w) ∨ ∃pat b. t=Cell pat (Cell b Nil) ∧
           (y=enc [i;b] ∨ ∃p. y=enc [Sym 38;p;enc [i;b]]))”,
 strip_tac >> strip_tac >> drule_all (Q.INST [‘env’|->‘[]’] singletonFacts27) >> strip_tac >>
 conj_tac >- metis_tac [viewReach27] >>
 drule_all project27 >> metis_tac []);
val form27=prove(
 “proofK k F e (formalsE xs) (enc ps) h path y c P ∧ scopedI ds xs e ∧
  ((∃i u. y=Cell i u ∧ i ≠ Sym 7 ∧ i ≠ Sym 8 ∧ i ≠ Sym 38) ∨ (∃pat base. y=enc [Sym 38;pat;base])) ⇒
  opformK xs ps (readO F (λx. 0) NodeO path env e) (readO T lab NodeO dest outer y) y”,
 strip_tac >- (simp [opformK_def] >> metis_tac []) >> metis_tac [viewForm27]);
val quoteNode27=prove(
 “proofK k F e (formalsE xs) (enc ps) h path (quoteD w) c (opH (quoteD w) P) ∧ scopedI ds xs e ⇒
   lowerK k xs ps F (quoteD w) (readO F (λx. 0) NodeO path env e)
      (readO T lab NodeO dest outer (quoteD w)) (opH (quoteD w) P)”,
 strip_tac >> drule_all quoteLower27 >> simp [quoteD_def] >> dec >> metis_tac []);
val closeQuote27=(irule quoteNode27 ORELSE irule (REWRITE_RULE [quoteD_def] quoteNode27)) >> metis_tac [];
val viewOp27=prove(
 “lowerK k xs ps T ys u v P ⇒
  opwireK a b u v ∧ opformK xs ps a b y ⇒ lowerK k xs ps F y a b (opH y P)”,
 metis_tac [lowerK_op]);
val closeView27=qpat_assum ‘acalls _ [_;_] _’ (fn run =>
 let val tag=hd (fst (listSyntax.dest_list (rand (rator (concl run)))))
 in drule viewShapes27 >> disch_then (qspecl_then [‘y'’,‘vs’,‘n’,‘^tag’,‘defsE p’] mp_tac) end) >>
 simp [] >> strip_tac >>
 TRY (gvs [quoteD_def] >> closeQuote27 >> NO_TAC) >>
 gvs [enc_def] >>
 qpat_x_assum ‘lowerK _ _ _ T _ _ _ _’ (fn th => irule (MATCH_MP viewOp27 th)) >>
 (conj_tac >| [
    (dec >> simp [opwireK_def]),
    (irule form27 >> simp [enc_def] >> metis_tac [])]);
val getNode27=qpat_assum ‘proofK _ T _ _ _ _ _ _ _ _’ (fn th =>
 qpat_assum ‘acalls _ [_;_] _’ (fn run =>
  mp_tac (Q.INST [‘ds’|->‘defsE p’] (MATCH_MP justify27 (CONJ th run))))) >>
 (impl_tac >- (simp [] >> (irule (REWRITE_RULE [enc_def] scopedI_unary) ORELSE
    irule (REWRITE_RULE [enc_def] scopedI_binary)) >> simp [])) >> strip_tac;
val complete27=audit27 >> shape27 >> changed27 >> getNode27 >>
 (closeQuote27 ORELSE closeView27);
