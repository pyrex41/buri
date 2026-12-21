open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory Gap5Theory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
open ColumnsETheory;
open VectorHTheory GatherITheory InvertTheory LexicalTheory ScopeETheory DriveETheory Work5Theory RulesETheory TotalETheory IssuedTheory;
open TreeHTheory;
open InductHTheory ForwardHTheory ScopeHTheory BlockHTheory;
open FreshJTheory ContextualJTheory ContextHTheory ColumnsJTheory;
val _=new_theory "DriverJ";
Definition termJ_def:
 termJ p q N l r y a b ⇔ certEnv p q N l a r b ∧
 (∀v. y = quoteD v ⇒ pure5 l a v)
End
Inductive argsJ:
[~nil:] argsJ p q N l r Nil (Lit Nil) (Lit Nil)
[~cons:] termJ p q N l r y a b ∧ argsJ p q N l r ys u v ⇒
 argsJ p q N l r (Cell y ys) (More a u) (More b v)
End
Theorem args_certJ:
 ∀ys a b. argsJ p q N l r ys a b ⇒ certEnv p q N l a r b
Proof
 ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’,‘l’,‘r’] argsJ_ind) >> simp [termJ_def] >>
 conj_tac >- (irule certEnv_value >> simp [leaf_def]) >> metis_tac [certEnv_pair]
QED
Theorem args_planJ:
 ∀ys ps a bs. LIST_REL literalOnlyE ys ps ∧ argsJ p q N l r (enc ys) a (spine5 bs) ⇒
 ∃obs. plan6 l ps a (spine5 (prune ps bs)) obs ∧
 (∀x y. MEM (x,y) obs ⇒ certEnv p q N l x r y)
Proof
 Induct >> Cases_on ‘ps’ >> Cases_on ‘bs’ >>
 simp [enc_def,Once argsJ_cases,spine5_def,prune_def] >> rpt strip_tac >> gvs []
 >- (qexists_tac ‘[]’ >> simp [plan6_end6]) >>
 res_tac >> rw [spine5_def]
 >- (fs [literalOnlyE_def,staticD_def,termJ_def] >> gvs [] >>
     metis_tac [plan6_omit])
 >> fs [termJ_def] >> metis_tac [plan6_keep,MEM,pairTheory.PAIR_EQ]
QED
Theorem dispatchJ:
 zipG r d = SOME recs ∧ MEM (enc [Sym i;enc ps]) (MAP FST recs) ∧
 ALOOKUP src i = SOME (xs,a) ∧ LENGTH xs = LENGTH ps ∧
 ALOOKUP dst (names i ps) = SOME (prune ps xs,b) ∧
 LIST_REL literalOnlyE ys ps ∧
 argsJ src dst (graphG src dst names r d) l t (enc ys) args (spine5 bs) ∧
 LIST_REL (shapeJ t) ys bs ∧ historyJ (Sym i) (LENGTH ys) h ∧
 acalls [T;F;F;F;T;T] [Sym i;enc ys;h] (edgeD (Sym i) ps ys why) ⇒
 certEnv src dst (graphG src dst names r d) l (Named i args) t
   (Named (names i ps) (spine5 (prune ps bs)))
Proof
 strip_tac >> drule_all args_planJ >> strip_tac >>
 irule certEnv_contextual >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >>
 simp [] >> rpt strip_tac >> drule_all enterJ >> strip_tac >>
 simp [graphG_def] >> metis_tac []
QED
Definition callJ_def:
 callJ k h name xs y P l t a b ⇔
 ∃i ps vals why bs args params u v recs.
 name=Sym i ∧ xs=enc vals ∧ y=edgeD name ps vals why ∧
 a=Named i args ∧ b=Named (k.idsH i ps) (spine5 (prune ps bs)) ∧ P l t args (spine5 bs) ∧
 zipG k.rawH k.whyH=SOME recs ∧ MEM (enc [Sym i;enc ps]) (MAP FST recs) ∧
 ALOOKUP k.srcH i=SOME (params,u) ∧ LENGTH params=LENGTH ps ∧
 ALOOKUP k.dstH (k.idsH i ps)=SOME (prune ps params,v) ∧ LIST_REL (shapeJ t) vals bs ∧ historyJ name (LENGTH vals) h
End
Inductive proofJ:
[~quote:] proofJ k F (enc [Sym 8;z]) vs ps h p (enc [Sym 8;z]) (Sym 166) (λ(l:envK) (r:envK) a b. a=Lit z ∧ b=Lit z)
[~variable:] acalls [F;T;F;T;F;T] [Sym i;vs;ps] y ⇒ proofJ k F (Sym i) vs ps h p y (Sym 116) (λ(l:envK) (r:envK) a b. ∃w. leaf l a=SOME w ∧ leaf r b=SOME w ∧ (∀u. y=quoteD u ⇒ w=u))
[~lambda:] proofJ k F e (Cell x vs) (Cell (Sym 9) ps) h (Cell (Num 0) p) y c P ⇒
 proofJ k F (enc [Sym 167;pol;x;e]) vs ps h p (enc [Sym 167;quoteD (enc [pol;p]);x;y]) (enc [Sym 175;p;pol;c]) (absJ x P)
[~perform:] proofJ k F e vs ps h (Cell (Num 0) p) y c P ⇒
 proofJ k F (enc [Sym 43;e]) vs ps h p (enc [Sym 43;y]) (enc [Sym 176;c]) (λ(l:envK) (r:envK) a b. ∃u v. a=Prim PerformK (More u (Lit Nil)) ∧ b=Prim PerformK (More v (Lit Nil)) ∧ P l r u v)
[~yes:] proofJ k F g vs ps h (Cell (Num 0) p) (enc [Sym 8;Sym 1]) gc P ∧
 proofJ k F t vs ps h (Cell (Num 1) p) y c Q ⇒
 proofJ k F (enc [Sym 15;g;t;e]) vs ps h p y (enc [Sym 51;gc;c]) (λ(l:envK) (r:envK) a b. ∃w u v. a=IfK w u v ∧ P l r w (Lit (Sym 1)) ∧ Q l r u b)
[~no:] proofJ k F g vs ps h (Cell (Num 0) p) (enc [Sym 8;Sym 0]) gc P ∧
 proofJ k F e vs ps h (Cell (Num 2) p) y c Q ⇒
 proofJ k F (enc [Sym 15;g;t;e]) vs ps h p y (enc [Sym 52;gc;c]) (λ(l:envK) (r:envK) a b. ∃w u v. a=IfK w u v ∧ P l r w (Lit (Sym 0)) ∧ Q l r v b)
[~open:] proofJ k F g vs ps h (Cell (Num 0) p) guard gc P ∧
 guard ≠ enc [Sym 8;Sym 1] ∧ guard ≠ enc [Sym 8;Sym 0] ∧
 proofJ k F t vs ps h (Cell (Num 1) p) y c Q ∧ proofJ k F e vs ps h (Cell (Num 2) p) z d R ⇒
 proofJ k F (enc [Sym 15;g;t;e]) vs ps h p (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d]) (λ(l:envK) (r:envK) a b. ∃w u v j m n. a=IfK w u v ∧ b=IfK j m n ∧ P l r w j ∧ Q l r u m ∧ R l r v n)
[~enter:] proofJ k T args vs ps h p xs cs P ∧ acalls [T;F;F;F;T;T] [name;xs;h] y ∧ orderedEdgeE name xs y ⇒
 proofJ k F (Cell (Sym 5) (Cell name args)) vs ps h p y (Cell (Sym 121) cs) (callJ k h name xs y P)
[~prim:] tag ≠ Sym 8 ∧ tag ≠ Sym 167 ∧ tag ≠ Sym 43 ∧ tag ≠ Sym 15 ∧ tag ≠ Sym 5 ∧
 proofJ k T args vs ps h p xs cs P ∧ acalls [F;T;T;T;F;T] [tag;xs] y ⇒
 proofJ k F (Cell tag args) vs ps h p y (Cell tag cs) (opH y P)
[~nil:] proofJ k T Nil vs ps h p Nil Nil (λ(l:envK) (r:envK) a b. a=Lit Nil ∧ b=Lit Nil)
[~cons:] proofJ k F x vs ps h (Cell (Num 0) p) y c P ∧ proofJ k T args vs ps h (Cell (Num 1) p) xs cs Q ⇒
 proofJ k T (Cell x args) vs ps h p (Cell y xs) (Cell c cs) (λ(l:envK) (r:envK) a b. ∃u v f g. a=More u v ∧ b=More f g ∧ P l r u f ∧ Q l r v g)
End
Theorem synthJ:
 ∀m x vs ps h p y c. deriveE m x vs ps h p y c ⇒ ∃pred. proofJ k m x vs ps h p y c pred
Proof
 ho_match_mp_tac deriveE_ind >> rpt conj_tac >| [
 (rpt strip_tac >> metis_tac [proofJ_quote]),
 (rpt strip_tac >> metis_tac [proofJ_variable]),
 (rpt strip_tac >> metis_tac [proofJ_lambda]),
 (rpt strip_tac >> metis_tac [proofJ_perform]),
 (rpt strip_tac >> metis_tac [proofJ_yes]),
 (rpt strip_tac >> metis_tac [proofJ_no]),
 (rpt strip_tac >> metis_tac [proofJ_open]),
 (rpt strip_tac >> metis_tac [proofJ_enter]),
 (rpt strip_tac >> metis_tac [proofJ_prim]),
 (rpt strip_tac >> metis_tac [proofJ_nil]),
 (rpt strip_tac >> metis_tac [proofJ_cons])]
QED
Theorem doubleJ:
 argsJ p q N l r ys (More f (More x (Lit Nil))) (More g (More z (Lit Nil))) ⇒
 certEnv p q N l f r g ∧ certEnv p q N l x r z
Proof simp [Once argsJ_cases] >> simp [Once argsJ_cases,termJ_def] >> metis_tac []
QED
val chooseT = SIMP_RULE (srw_ss()) [] (Q.INST [‘test’|->‘T’] certEnv_chosen);
val chooseF = SIMP_RULE (srw_ss()) [] (Q.INST [‘test’|->‘F’] certEnv_chosen);
Theorem inductJ:
 ∀m x vs ps h p y c P. proofJ k m x vs ps h p y c P ⇒
 ∀l r a b. P l r a b ⇒
 if m then argsJ k.srcH k.dstH (netH k) l r y a b
 else termJ k.srcH k.dstH (netH k) l r y a b
Proof
 ho_match_mp_tac (Q.SPEC ‘k’ proofJ_ind) >> rpt conj_tac >| [
 (simp [termJ_def,quoteD_def,enc_def] >> metis_tac [certEnv_value,pure5_leaf,leaf_def]),
 (simp [termJ_def] >> metis_tac [certEnv_value,pure5_leaf]),
 (simp [termJ_def,quoteD_def,enc_def] >> metis_tac [abstractionJ]),
 (simp [termJ_def,quoteD_def,enc_def] >> rpt strip_tac >> gvs [] >>
 irule certEnv_prim >> irule certEnv_pair >> metis_tac [certEnv_value,leaf_def]),
 (simp [termJ_def,quoteD_def,enc_def] >> metis_tac [chooseT,pure5_yes]),
 (simp [termJ_def,quoteD_def,enc_def] >> metis_tac [chooseF,pure5_no]),
 (simp [termJ_def,quoteD_def,enc_def] >> metis_tac [certEnv_branch]),
 (simp [callJ_def,termJ_def,netH_def] >> rpt strip_tac >> gvs [] >>
 TRY (fs [edgeD_def,quoteD_def,enc_def] >> NO_TAC) >>
 irule dispatchJ >> metis_tac [edge_columnsH]),
 (simp [opH_def,termJ_def] >> rpt strip_tac >> gvs [quoteD_def,enc_def] >>
 metis_tac [pure5_leaf,leaf_def,certEnv_computed,certEnv_prim,args_certJ,doubleJ,certEnv_seq,certEnv_invoke]),
 simp [argsJ_nil], (simp [] >> metis_tac [argsJ_cons])]
QED
Definition issuedJ_def:
 issuedJ k p ((key,v,y,c),P) ⇔ ∃i ps vs e h.
 key=enc [Sym i;enc ps] ∧ ALOOKUP (defsE p) i=SOME (formalsE vs,e) ∧
 v=enc (prune ps (MAP Sym vs)) ∧ LENGTH vs=LENGTH ps ∧ specLegalRow p (i,ps) h e ∧
 proofJ k F e (formalsE vs) (enc ps) (enc h) (enc [Sym i]) y c P
End
Definition localJ_def:
 localJ k ((key,v,y,c),P) ⇔ ∀i ps xs vs a b.
 key=enc [Sym i;enc ps] ∧ ALOOKUP k.srcH i=SOME (xs,a) ∧ LENGTH xs=LENGTH ps ∧
 ALOOKUP k.dstH (k.idsH i ps)=SOME (prune ps xs,b) ∧ LIST_REL holds ps vs ⇒
 P (ZIP (xs,vs)) (ZIP (prune ps xs,prune ps vs)) a b
End
Theorem buildJ:
 ∀rows. EVERY (signedG p) rows ⇒ ∃checks. MAP FST checks=rows ∧ EVERY (issuedJ k p) checks
Proof
 Induct >> simp [] >>
 gen_tac >> PairCases_on ‘h’ >> simp [signedG_def] >> rpt strip_tac >>
 res_tac >> drule (Q.INST [‘k’|->‘k’] synthJ) >> disch_then (qspec_then ‘k’ strip_assume_tac) >>
 qexists_tac ‘((h0,h1,h2,h3),pred)::checks’ >> simp [issuedJ_def] >> metis_tac []
QED
Theorem closeJ:
 zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedJ k p) checks ∧
 EVERY (localJ k) checks ⇒ closedEnv k.srcH k.dstH (netH k)
Proof
 simp [closedEnv_def,EVERY_MEM] >> rpt strip_tac >>
 qpat_x_assum ‘netH _ _ _ _ _’ (strip_assume_tac o REWRITE_RULE [netH_def,graphG_def]) >>
 gvs [MEM_MAP] >> PairCases_on ‘y'’ >> gvs [] >>
 res_tac >> fs [issuedJ_def,localJ_def] >>
 drule inductJ >> simp [termJ_def] >> metis_tac []
QED
Theorem driverJ:
 ∀k p s. specWF p ∧ specOnline p s k.rawH k.whyH ⇒
 specUniqueTargets k.rawH k.whyH ∧ specSitesResolved p k.rawH k.whyH ∧ specEntry p s k.rawH k.whyH ∧
 ∃checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedJ k p) checks ∧
 (EVERY (localJ k) checks ⇒ closedEnv k.srcH k.dstH (netH k))
Proof
 rpt gen_tac >> strip_tac >> drule_all structural_graphF >> simp [] >> strip_tac >>
 drule_all universal_rowsG >> strip_tac >> drule (Q.INST [‘k’|->‘k’] buildJ) >> disch_then (qspec_then ‘k’ mp_tac) >>
 strip_tac >> qexists_tac ‘checks’ >> simp [] >> metis_tac [closeJ]
QED
val _=export_theory();
