val denotes=Define ‘denB e b ⇔ ∀P s env. abiB P s ⇒ goesB P s env e (VBool b)’;
val both=Define ‘bothB a b = EIf a b (EBool F)’;
val either=Define ‘eitherB a b = EIf a (EBool T) b’;
val negate=Define ‘negB a=EIf a (EBool F) (EBool T)’;
val same=Define ‘eqB x y=ECall [1] [litB x;litB y]’;
val denBool=prove(“denB (EBool b) b”,simp [denotes,boolOK]);
val denEq=prove(“denB (eqB x y) (x=y)”,simp [denotes,same] >> metis_tac [litOK,equalB]);
val denAnd=prove(“denB e a ∧ denB f b ⇒ denB (bothB e f) (a ∧ b)”,
 simp [denotes,both] >> metis_tac [boolOK,SIMP_RULE (srw_ss()) [] (Q.INST [‘z’|->‘F’] ifB)]);
val denOr=prove(“denB e a ∧ denB f b ⇒ denB (eitherB e f) (a ∨ b)”,
 simp [denotes,either] >> metis_tac [boolOK,SIMP_RULE (srw_ss()) [] (Q.INST [‘y’|->‘T’] ifB)]);
val denNeg=prove(“denB e a ⇒ denB (negB e) (¬a)”,
 simp [denotes,negate] >> metis_tac [boolOK,SIMP_RULE (srw_ss()) [] (Q.INST [‘y’|->‘F’,‘z’|->‘T’] ifB)]);
val memCode=Define ‘(memB k []=EBool F) ∧
 (memB k (x::xs)=eitherB (eqB k x) (memB k xs))’;
val denMem=prove(“∀xs. denB (memB k xs) (MEM k xs)”,
 Induct >> simp [memCode,denBool] >> metis_tac [denOr,denEq]);
val distinctCode=Define ‘(uniqB []=EBool T) ∧
 (uniqB (x::xs)=bothB (negB (memB x xs)) (uniqB xs))’;
val denUniq=prove(“∀xs. denB (uniqB xs) (ALL_DISTINCT xs)”,
 Induct >> simp [distinctCode,denBool] >> metis_tac [denAnd,denNeg,denMem]);
val coverCode=Define ‘
 (coverB Nil keys=EBool T) ∧
 (coverB (Cell (Cell k (Cell Nil Nil)) tail) keys=bothB (memB k (argsK keys)) (coverB tail keys)) ∧
 (coverB _ _=EBool F)’;
val coverOK=prove(
 “∀z keys. denB (coverB z keys) (sc_cover z keys)”,
 ho_match_mp_tac sc_cover_ind >> simp [coverCode,sc_cover_def,denBool] >>
 metis_tac [denAnd,denMem]);
val ans=Define ‘(ansB ([],OK v) want=eqB v want) ∧ (ansB _ _=EBool F)’;
val ansOK=prove(
 “∀a want. denB (ansB a want) (a=Specialize$ret want)”,
 Cases >> Cases_on ‘q’ >> Cases_on ‘r’ >> simp [ans,SpecializeTheory.ret_def,denEq,denBool]);
val dep=Define ‘(depB ([],OK v) keys=coverB v keys) ∧ (depB _ _=EBool F)’;
val depOK=prove(
 “∀a keys. denB (depB a keys) (case a of ([],OK v) => sc_cover v keys | _ => F)”,
 Cases >> Cases_on ‘q’ >> Cases_on ‘r’ >> simp [dep,coverOK,denBool]);
