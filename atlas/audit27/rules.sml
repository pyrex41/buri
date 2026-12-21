val inv27=Cases >- zero;
val known27=prove(“∀n i x t. run onlineV3 n ^kn [Cell i (Cell x t)] unused=ret (Sym 1) ⇒ i=Sym 8”,
 inv27 >> rpt gen_tac >> inv "known" >> gvs [pairD_def,ret_eq,bool1]);
val proj27=prove(“∀n i x xs v. run onlineV3 n ^prj [i;Cell (Sym 38) x;xs] unused=ret v ⇒
 v=Cell i xs ∨ MEM i [Sym 19;Sym 20;Sym 37]”,
 inv27 >> rpt gen_tac >> inv "project" >> simp []);
val unary27=prove(“∀n i x xs v. run onlineV3 n ^un [i;x;xs] unused=ret v ⇒
 v=Cell i xs ∨ (i ≠ Sym 23 ∧ ∃w. v=quoteD w)”,
 inv27 >> rpt gen_tac >> inv "unary" >> simp [quoteD_def] >> metis_tac []);
val arith27=prove(“∀n i x z xs v. run onlineV3 n ^ari [i;x;z;xs] unused=ret v ⇒
 v=Cell i xs ∨ (MEM i [Sym 16;Sym 29;Sym 62;Sym 63] ∧ ∃w. v=quoteD w)”,
 inv27 >> rpt gen_tac >> inv "arithmetic" >> simp [quoteD_def]);
val binary27=prove(“∀n i x z xs v. run onlineV3 n ^bi [i;x;z;xs] unused=ret v ⇒
 v=Cell i xs ∨ (MEM i [Sym 7;Sym 17;Sym 16;Sym 29;Sym 62;Sym 63] ∧ ∃w. v=quoteD w)”,
 inv27 >> rpt gen_tac >> inv "binary" >> TRY (drule arith27) >> simp [quoteD_def] >> metis_tac []);
val unCase27=prove(“∀n i x v. run onlineV3 n ^prim [i;Cell x Nil] unused=ret v ⇒
 v=Cell i (Cell x Nil) ∨
 ((∃t. x=Cell (Sym 38) t) ∧ MEM i [Sym 19;Sym 20;Sym 37]) ∨
 ((∃a t. x=Cell (Sym 8) (Cell a t)) ∧ i ≠ Sym 23 ∧ ∃w. v=quoteD w)”,
 inv27 >> rpt gen_tac >> inv "primitive" >> gvs [bool1,pairD_def,ret_eq] >>
 TRY (drule proj27 >> simp [] >> NO_TAC) >>
 drule known27 >> strip_tac >> gvs [] >> drule unary27 >> simp []);
val binCase27=prove(“∀n i x z v. run onlineV3 n ^prim [i;Cell x (Cell z Nil)] unused=ret v ⇒
 v=Cell i (Cell x (Cell z Nil)) ∨ MEM i [Sym 19;Sym 20;Sym 37] ∨
 ((∃a t. x=Cell (Sym 8) (Cell a t)) ∧ (∃b u. z=Cell (Sym 8) (Cell b u)) ∧
 MEM i [Sym 7;Sym 17;Sym 16;Sym 29;Sym 62;Sym 63] ∧ ∃w. v=quoteD w)”,
 inv27 >> rpt gen_tac >> inv "primitive" >> gvs [bool1,pairD_def,ret_eq] >>
 TRY (drule proj27 >> simp [] >> NO_TAC) >>
 imp_res_tac known27 >> gvs [] >> drule binary27 >> simp [] >> metis_tac []);
val run27=prove(“acalls t xs y ⇒ ∃n. run onlineV3 n t xs unused=ret y”,
 simp [acalls_def,yields_def] >> metis_tac [LESS_EQ_REFL]);
val changed27=fork27 >| [gvs [] >> keep27,
 drule run27 >> strip_tac >> (drule unCase27 ORELSE drule binCase27) >> simp [] >> rpt strip_tac >> gvs []];
val probeGap27=prove(“∃y a P. lowerK k [] [] F y a (Lit (Num 1)) P ∧
 scopeJ [] [] [] [] [] a (Lit (Num 1)) ∧ probeE [] a = SOME (Num 2)”,
 qexistsl_tac [‘enc [Sym 8;Num 1]’,‘IfK (Lit (Sym 0)) (Lit (Num 1)) (Lit (Num 2))’] >>
 simp [probeE_def,root_scopeJ,scopeJ_def,visibleJ_def,used_def] >>
 irule_at Any selT >> irule_at Any lowerK_quote >> irule_at Any lowerK_quote >> simp []);
val dec= rpt (CHANGED_TAC (simp [Once readO_def,makeO_def,policyM_def,fieldL_def,argsK_def,unsymJ_def]));
val unaryReach27=prove(“reachL k F y ⇒ reachL k T (Cell (Cell (Sym 8) t) Nil)”,
 simp [reachL_def] >> strip_tac >> qexistsl_tac [‘rs'’,‘[]’] >> simp [] >> metis_tac [scan_cons,scan_nil,scan_quote,APPEND_NIL]);
val binaryReach27=prove(“reachL k F y ⇒ reachL k T (Cell (Cell (Sym 8) t) (Cell (Cell (Sym 8) u) Nil))”,
 simp [reachL_def] >> strip_tac >> qexistsl_tac [‘rs'’,‘[]’] >> simp [] >> metis_tac [scan_cons,scan_nil,scan_quote,APPEND_NIL]);
val fold27= qpat_x_assum ‘acalls _ _ (quoteD _)’ assume_tac >>
 qpat_x_assum ‘reachL _ T _ ⇒ _’ (fn th => SUBGOAL_THEN (rand(rator(concl th))) (fn u=>assume_tac (MP th u)) >- metis_tac [unaryReach27,binaryReach27]) >>
 fs [quoteD_def] >> dec >> irule (REWRITE_RULE [quoteD_def] lowerK_fold);
