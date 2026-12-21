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
open DriverJTheory ContextualJTheory;
open TablesJTheory;
open ContextHTheory ColumnsJTheory CoverageJTheory;
open LocalJTheory AutoEscapeTheory FreshJTheory;
open ProjectKTheory ScopeKTheory RejectKTheory RejectHTheory WitnessJTheory;
open BoundsKTheory ColumnsKTheory ContextualKTheory DriverKTheory CaptureJTheory LocalETheory;
val _=new_theory "LowerK";
(* The residual claim depends on the mode, expression or argument spine. *)
Definition colsK_def:
 colsK t y b ⇔ ∃ys bs. y=enc ys ∧ b=spine5 bs ∧ LIST_REL (shapeK t) ys bs
End
Theorem cons_colsK:
 shapeK t x a ∧ colsK t xs b ⇒ colsK t (Cell x xs) (More a b)
Proof
 simp [colsK_def] >> strip_tac >> qexistsl_tac [‘x::ys’,‘a::bs’] >> simp [enc_def,spine5_def]
QED
Theorem columnsK:
 colsK t (enc ys) (spine5 bs) ⇒ LIST_REL (shapeK t) ys bs
Proof
 ‘∀as1 as2. spine5 as1=spine5 as2 ⇒ as1=as2’ by
 (Induct >> Cases_on ‘as2’ >> simp [spine5_def]) >>
 simp [colsK_def] >> metis_tac []
QED
Theorem leafK:
 scopeJ xs ps vs l t (Var i) b ∧ MEM i xs ∧ emitVarJ i y b ∧
 acalls [F;T;F;T;F;T] [Sym i;formalsE xs;enc ps] y ⇒
 shapeK t y b ∧ ∃v. leaf l (Var i)=SOME v ∧ leaf t b=SOME v ∧ (∀u. y=quoteD u ⇒ v=u)
Proof
 simp [scopeJ_def,visibleJ_def,used_def] >> strip_tac >>
 drule_all bindingJ >> strip_tac >> drule RulesETheory.alookup_run >> strip_tac >>
 ‘y=y'’ by metis_tac [Work5Theory.w_unique_call] >>
 ‘emitVarJ i y b'’ by (fs [variableOKJ_def,emitVarJ_def] >> metis_tac []) >>
 ‘b=b'’ by metis_tac [emit_uniqueJ] >>
 fs [variableOKJ_def] >> rpt strip_tac >> gvs [literalK,variableK,used_def,leaf_def] >>
 TRY (irule viewK >> metis_tac [] >> NO_TAC) >> fs [quoteD_def,enc_def]
QED
Definition opwireK_def:
 opwireK a b u v ⇔
 (∃opn. a=Prim opn u ∧ b=Prim opn v) ∨
 ∃f x g z. u=More f (More x (Lit Nil)) ∧ v=More g (More z (Lit Nil)) ∧
 ((a=Invoke f x ∧ b=Invoke g z) ∨ (a=SeqK f x ∧ b=SeqK g z))
End
Theorem op_scopeK:
 opwireK a b u v ∧ scopeJ xs ps vs l r a b ⇒ scopeJ xs ps vs l r u v
Proof simp [opwireK_def] >> rpt strip_tac >> gvs [] >> fs [scopeJ_def,visibleJ_def,used_def] >> metis_tac []
QED
Definition opformK_def:
 opformK xs ps a b y ⇔
 (∃tag rest. y=Cell tag rest ∧ tag ≠ Sym 8 ∧ tag ≠ Sym 7 ∧ tag ≠ Sym 38) ∨
 (∃pat base. y=enc [Sym 38;pat;base] ∧
   ∀vs l t v. scopeJ xs ps vs l t a b ∧ satC (inferBoundK t b) v ⇒ holds pat v)
End
Theorem op_shapeK:
 opformK xs ps a b y ∧ scopeJ xs ps vs l r a b ⇒ shapeK r y b ∧ ∀v. y ≠ quoteD v
Proof simp [opformK_def] >> rpt strip_tac >> gvs []
 >> TRY (irule opaqueK >> simp [] >> NO_TAC)
 >> TRY (irule projected_viewK >> metis_tac [] >> NO_TAC) >> fs [quoteD_def,enc_def]
QED
Definition alignCallK_def:
 alignCallK k h i qs ⇔ ∃recs params u v.
 zipG k.rawH k.whyH=SOME recs ∧ MEM (enc [Sym i;enc qs]) (MAP FST recs) ∧
 ALOOKUP k.srcH i=SOME (params,u) ∧ LENGTH params=LENGTH qs ∧
 ALOOKUP k.dstH (k.idsH i qs)=SOME (prune qs params,v) ∧ historyJ (Sym i) (LENGTH qs) h
End
(* The predicate argument indexes the issued derivation. No rule assumes
   that the predicate holds. Body positions and tags are supplied by proofK. *)
Inductive lowerK:
[~quote:] lowerK k xs ps F (enc [Sym 8;z]) (Lit z) (Lit z)
 (λ(l:envK) (r:envK) a b. a=Lit z ∧ b=Lit z)
[~var:] MEM i xs ∧ emitVarJ i y b ∧ acalls [F;T;F;T;F;T] [Sym i;formalsE xs;enc ps] y ⇒
 lowerK k xs ps F y (Var i) b
 (λ(l:envK) (r:envK) a b. ∃w. leaf l a=SOME w ∧ leaf r b=SOME w ∧ (∀u. y=quoteD u ⇒ w=u))
[~nil:] lowerK k xs ps T Nil (Lit Nil) (Lit Nil)
 (λ(l:envK) (r:envK) a b. a=Lit Nil ∧ b=Lit Nil)
[~cons:] lowerK k xs ps F y a b P ∧ lowerK k xs ps T ys u v Q ⇒
 lowerK k xs ps T (Cell y ys) (More a u) (More b v)
 (λ(l:envK) (r:envK) a b. ∃u v f g. a=More u v ∧ b=More f g ∧ P l r u f ∧ Q l r v g)
[~perform:] lowerK k xs ps F y u v P ⇒
 lowerK k xs ps F (enc [Sym 43;y]) (Prim PerformK (More u (Lit Nil))) (Prim PerformK (More v (Lit Nil)))
 (λ(l:envK) (r:envK) a b. ∃u v. a=Prim PerformK (More u (Lit Nil)) ∧ b=Prim PerformK (More v (Lit Nil)) ∧ P l r u v)
[~select:] lowerK k xs ps F test g (Lit flag) P ∧ lowerK k xs ps F y (if pick then a else b) v Q ⇒
 lowerK k xs ps F y (IfK g a b) v
 (λ(l:envK) (r:envK) a b. ∃w u v. a=IfK w u v ∧ P l r w (Lit flag) ∧ Q l r (if pick then u else v) b)
[~branch:] lowerK k xs ps F guard g j P ∧ lowerK k xs ps F y a m Q ∧ lowerK k xs ps F z b n R ⇒
 lowerK k xs ps F (enc [Sym 15;guard;y;z]) (IfK g a b) (IfK j m n)
 (λ(l:envK) (r:envK) a b. ∃w u v j m n. a=IfK w u v ∧ b=IfK j m n ∧ P l r w j ∧ Q l r u m ∧ R l r v n)
[~shared:] lowerK k (i::xs) (Sym 9::ps) F y a b P ∧
 used (Lam site (SOME i) a)=[] ∧ used (Lam site (SOME i) b)=[] ⇒
 lowerK k xs ps F (enc [Sym 167;hdr;Sym i;y]) (Lam site (SOME i) a) (Lam site (SOME i) b) (absJ (Sym i) P)
[~fresh:] lowerK k (i::xs) (Sym 9::ps) F y a b P ∧ markerId ≠ i ∧ ¬MEM markerId (used b) ∧
 MEM capId xs ∧ MEM capId (used (Lam site (SOME i) a)) ⇒
 lowerK k xs ps F (enc [Sym 167;hdr;Sym i;y]) (Lam site (SOME i) a)
 (Local markerId (Lit (Num 0)) (Lam site (SOME i) (SeqK (Var markerId) b))) (absJ (Sym i) P)
[~fold:] (∀vs l t. scopeJ xs ps vs l t a (Lit z) ⇒ probeE l a=SOME z) ⇒
 lowerK k xs ps F (quoteD z) a (Lit z) (opH (quoteD z) P)
[~op:] lowerK k xs ps T ys u v P ∧ opwireK a b u v ∧ opformK xs ps a b y ⇒
 lowerK k xs ps F y a b (opH y P)
[~pair:] lowerK k xs ps T (enc [x;y]) u (More a (More b (Lit Nil))) P ⇒
 lowerK k xs ps F (enc [Sym 7;x;y]) (Prim ConsK u) (Prim ConsK (More a (More b (Lit Nil)))) (opH (enc [Sym 7;x;y]) P)
[~enter:] lowerK k xs ps T (enc vals) u (spine5 bs) P ∧
 alignCallK k h i qs ∧ LENGTH vals=LENGTH qs ∧
 (∀j. MEM j (used (spine5 bs)) ⇒ MEM j (used (spine5 (prune qs bs)))) ⇒
 lowerK k xs ps F (edgeD (Sym i) qs vals why) (Named i u)
 (Named (k.idsH i qs) (spine5 (prune qs bs)))
 (routeK k h (Sym i) (enc vals) (edgeD (Sym i) qs vals why) P)
End
val _=export_theory();
