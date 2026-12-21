open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory Gap5Theory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
open ColumnsETheory;
open VectorHTheory GatherITheory InvertTheory LexicalTheory ScopeETheory DriveETheory Work5Theory RulesETheory TotalETheory IssuedTheory;
val _=new_theory "TreeH";
Datatype:
 linkH = <| srcH:functions; dstH:functions; idsH:num -> datum list -> num; rawH:datum; whyH:datum |>
End
Definition netH_def:
 netH k = graphG k.srcH k.dstH k.idsH k.rawH k.whyH
End
Definition callH_def:
 callH k name xs y P l t a b ⇔
 ∃i ps vals why bs args params u v recs.
 name=Sym i ∧ xs=enc vals ∧ y=edgeD name ps vals why ∧
 a=Named i args ∧ b=Named (k.idsH i ps) (spine5 (prune ps bs)) ∧ P l t args (spine5 bs) ∧
 zipG k.rawH k.whyH=SOME recs ∧ MEM (enc [Sym i;enc ps]) (MAP FST recs) ∧
 ALOOKUP k.srcH i=SOME (params,u) ∧ LENGTH params=LENGTH ps ∧
 ALOOKUP k.dstH (k.idsH i ps)=SOME (prune ps params,v) ∧ entailsH ps (spine5 (prune ps bs))
End
Definition opH_def:
 opH y P l t a b ⇔
 (∃v. y=quoteD v ∧ pure5 l a v ∧ b=Lit v) ∨
 ((∀v. y ≠ quoteD v) ∧
 ((∃u v opn. P l t u v ∧ a=Prim opn u ∧ b=Prim opn v) ∨
 (∃f x g z. P l t (More f (More x (Lit Nil))) (More g (More z (Lit Nil))) ∧
 ((a=Invoke f x ∧ b=Invoke g z) ∨ (a=SeqK f x ∧ b=SeqK g z)))))
End
Definition absH_def:
 absH x P l t a b ⇔ ∃site i u v.
 x=Sym i ∧ a=Lam site (SOME i) u ∧ b=Lam site (SOME i) v ∧
 ((captures (SOME i) u l=[]) ⇔ (captures (SOME i) v t=[])) ∧
 ∀w. P ((i,w)::captures (SOME i) u l) ((i,w)::captures (SOME i) v t) u v
End
Inductive proofH:
[~quote:] proofH k F (enc [Sym 8;z]) vs ps h p (enc [Sym 8;z]) (Sym 166) (λ(l:envK) (r:envK) a b. a=Lit z ∧ b=Lit z)
[~variable:] acalls [F;T;F;T;F;T] [Sym i;vs;ps] y ⇒ proofH k F (Sym i) vs ps h p y (Sym 116) (λ(l:envK) (r:envK) a b. ∃w. leaf l a=SOME w ∧ leaf r b=SOME w ∧ (∀u. y=quoteD u ⇒ w=u))
[~lambda:] proofH k F e (Cell x vs) (Cell (Sym 9) ps) h (Cell (Num 0) p) y c P ⇒
 proofH k F (enc [Sym 167;pol;x;e]) vs ps h p (enc [Sym 167;quoteD (enc [pol;p]);x;y]) (enc [Sym 175;p;pol;c]) (absH x P)
[~perform:] proofH k F e vs ps h (Cell (Num 0) p) y c P ⇒
 proofH k F (enc [Sym 43;e]) vs ps h p (enc [Sym 43;y]) (enc [Sym 176;c]) (λ(l:envK) (r:envK) a b. ∃u v. a=Prim PerformK (More u (Lit Nil)) ∧ b=Prim PerformK (More v (Lit Nil)) ∧ P l r u v)
[~yes:] proofH k F g vs ps h (Cell (Num 0) p) (enc [Sym 8;Sym 1]) gc P ∧
 proofH k F t vs ps h (Cell (Num 1) p) y c Q ⇒
 proofH k F (enc [Sym 15;g;t;e]) vs ps h p y (enc [Sym 51;gc;c]) (λ(l:envK) (r:envK) a b. ∃w u v. a=IfK w u v ∧ P l r w (Lit (Sym 1)) ∧ Q l r u b)
[~no:] proofH k F g vs ps h (Cell (Num 0) p) (enc [Sym 8;Sym 0]) gc P ∧
 proofH k F e vs ps h (Cell (Num 2) p) y c Q ⇒
 proofH k F (enc [Sym 15;g;t;e]) vs ps h p y (enc [Sym 52;gc;c]) (λ(l:envK) (r:envK) a b. ∃w u v. a=IfK w u v ∧ P l r w (Lit (Sym 0)) ∧ Q l r v b)
[~open:] proofH k F g vs ps h (Cell (Num 0) p) guard gc P ∧
 guard ≠ enc [Sym 8;Sym 1] ∧ guard ≠ enc [Sym 8;Sym 0] ∧
 proofH k F t vs ps h (Cell (Num 1) p) y c Q ∧ proofH k F e vs ps h (Cell (Num 2) p) z d R ⇒
 proofH k F (enc [Sym 15;g;t;e]) vs ps h p (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d]) (λ(l:envK) (r:envK) a b. ∃w u v j m n. a=IfK w u v ∧ b=IfK j m n ∧ P l r w j ∧ Q l r u m ∧ R l r v n)
[~enter:] proofH k T args vs ps h p xs cs P ∧ acalls [T;F;F;F;T;T] [name;xs;h] y ∧ orderedEdgeE name xs y ⇒
 proofH k F (Cell (Sym 5) (Cell name args)) vs ps h p y (Cell (Sym 121) cs) (callH k name xs y P)
[~prim:] tag ≠ Sym 8 ∧ tag ≠ Sym 167 ∧ tag ≠ Sym 43 ∧ tag ≠ Sym 15 ∧ tag ≠ Sym 5 ∧
 proofH k T args vs ps h p xs cs P ∧ acalls [F;T;T;T;F;T] [tag;xs] y ⇒
 proofH k F (Cell tag args) vs ps h p y (Cell tag cs) (opH y P)
[~nil:] proofH k T Nil vs ps h p Nil Nil (λ(l:envK) (r:envK) a b. a=Lit Nil ∧ b=Lit Nil)
[~cons:] proofH k F x vs ps h (Cell (Num 0) p) y c P ∧ proofH k T args vs ps h (Cell (Num 1) p) xs cs Q ⇒
 proofH k T (Cell x args) vs ps h p (Cell y xs) (Cell c cs) (λ(l:envK) (r:envK) a b. ∃u v f g. a=More u v ∧ b=More f g ∧ P l r u f ∧ Q l r v g)
End
Theorem synthH:
 ∀m x vs ps h p y c. deriveE m x vs ps h p y c ⇒ ∃pred. proofH k m x vs ps h p y c pred
Proof
 ho_match_mp_tac deriveE_ind >> rpt conj_tac >| [
 (rpt strip_tac >> metis_tac [proofH_quote]),
 (rpt strip_tac >> metis_tac [proofH_variable]),
 (rpt strip_tac >> metis_tac [proofH_lambda]),
 (rpt strip_tac >> metis_tac [proofH_perform]),
 (rpt strip_tac >> metis_tac [proofH_yes]),
 (rpt strip_tac >> metis_tac [proofH_no]),
 (rpt strip_tac >> metis_tac [proofH_open]),
 (rpt strip_tac >> metis_tac [proofH_enter]),
 (rpt strip_tac >> metis_tac [proofH_prim]),
 (rpt strip_tac >> metis_tac [proofH_nil]),
 (rpt strip_tac >> metis_tac [proofH_cons])]
QED
val _=export_theory();
