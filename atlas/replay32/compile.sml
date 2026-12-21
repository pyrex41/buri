val ok2=prove(
 “readyR P s ∧ goesB P s rho e (wireB x) ∧ goesB P s rho f (wireB y) ∧
 binaryR opn ∧ stepK opn [x;y] w=(OK z,t) ⇒
 goesB P s rho (twoR opn e f) (wireB z)”,
 strip_tac >> drule abiR >> strip_tac >> fs [binaryOp] >> gvs (op2::arithR)
 >- (simp [wire] >> irule consB >> simp [])
 >- (irule truthR >> simp [] >> irule equalB >> simp []) >>
 Cases_on ‘x’ >> Cases_on ‘y’ >> gvs arithR >> TRY (BasicProvers.EVERY_CASE_TAC) >> gvs arithR >>
 TRY (irule truthR >> simp []) >> irule callB >> simp [] >>
 qpat_x_assum ‘goesB _ _ _ e _’ (fn t=>qpat_x_assum ‘goesB _ _ _ f _’ (fn u=>
 MAP_EVERY EXISTS_TAC [rand(concl t),rand(concl u)] >> assume_tac t >> assume_tac u)) >>
 drule (slot “6:num”) >> drule (slot “7:num”) >> drule (slot “8:num”) >>
 drule (slot “9:num”) >> simp [] >> rpt strip_tac >> fs (wire::rulesR));
val arities=prove(
 “(unaryR opn ∨ binaryR opn) ∧ stepK opn xs w=(OK z,t) ⇒
 (unaryR opn ∧ ∃x. xs=[x]) ∨ (binaryR opn ∧ ∃x y. xs=[x;y])”,
 simp [unaryOp,binaryOp] >> rpt strip_tac >> gvs [] >>
 Cases_on ‘xs’ >> gvs [stepK_def,bad_def] >>
 Cases_on ‘t'’ >> gvs [stepK_def,bad_def] >> Cases_on ‘t''’ >> gvs [stepK_def,bad_def]);
val emitPrim=Define ‘emitPrimR opn arg =
 ELet [1] arg (if unaryR opn then oneR opn (ECall [2] [EVar [1]])
 else twoR opn (ECall [2] [EVar [1]]) (ECall [2] [ECall [3] [EVar [1]]]))’;
val primOK=prove(
 “readyR P s ∧ goesB P s rho a (wireB xs) ∧
 (unaryR opn ∨ binaryR opn) ∧ stepK opn (argsK xs) w=(OK z,t) ⇒
 goesB P s rho (emitPrimR opn a) (wireB z)”,
 strip_tac >> simp [emitPrim] >> irule letR >> simp [] >> qexists_tac ‘wireB xs’ >> simp [] >>
 ‘goesB P s (([1],wireB xs)::rho) (EVar [1]) (wireB xs)’ by (irule varOK >> simp [lookup_def,text_eqb_def])
 >- (‘¬binaryR opn’ by fs [unaryOp,binaryOp] >> ‘∃x. argsK xs=[x]’ by metis_tac [arities] >>
 Cases_on ‘xs’ >> gvs [argsK_def] >> metis_tac [ok1,headR]) >>
 ‘¬unaryR opn’ by fs [unaryOp,binaryOp] >>
 ‘∃x y. argsK xs=[x;y]’ by metis_tac [arities] >>
 Cases_on ‘xs’ >> gvs [argsK_def] >> Cases_on ‘d0’ >> gvs [argsK_def] >>
 metis_tac [ok2,headR,tailR]);
