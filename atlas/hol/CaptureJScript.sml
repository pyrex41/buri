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
val _=new_theory "CaptureJ";
Definition visibleJ_def:
 visibleJ a l base ⇔ ∀i. MEM i (used a) ⇒ ALOOKUP (l:envK) i = ALOOKUP base i
End
Definition scopeJ_def:
 scopeJ xs ps vs l r a b ⇔ LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧
 visibleJ a l (ZIP (xs,vs)) ∧ visibleJ b r (ZIP (prune ps xs,prune ps vs))
End
Theorem root_scopeJ:
 LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ⇒
 scopeJ xs ps vs (ZIP (xs,vs)) (ZIP (prune ps xs,prune ps vs)) a b
Proof simp [scopeJ_def,visibleJ_def]
QED
Theorem sub_scopeJ:
 scopeJ xs ps vs l r a b ∧ (∀i. MEM i (used u) ⇒ MEM i (used a)) ∧
 (∀i. MEM i (used v) ⇒ MEM i (used b)) ⇒ scopeJ xs ps vs l r u v
Proof simp [scopeJ_def,visibleJ_def] >> metis_tac []
QED
Theorem lam_visibleJ:
 visibleJ (Lam site (SOME i) a) l base ⇒
 visibleJ a ((i,w)::captures (SOME i) a l) ((i,w)::base)
Proof
 simp [visibleJ_def,used_def,MEM_FILTER,ALOOKUP_def] >> rpt strip_tac >>
 rw [] >> metis_tac [filtered_slot,optionTheory.SOME_11]
QED
Theorem slot_visibleJ:
 z ≠ i ∧ ¬MEM z (used b) ∧
 visibleJ (Local z (Lit (Num 0)) (Lam site (SOME i) (SeqK (Var z) b))) r base ⇒
 visibleJ b ((i,w)::captures (SOME i) (SeqK (Var z) b) ((z,Num 0)::r)) ((i,w)::base)
Proof
 simp [visibleJ_def,used_def,MEM_FILTER,ALOOKUP_def] >> rpt strip_tac >> rw [] >>
 ‘ALOOKUP (captures (SOME i) (SeqK (Var z) b) ((z,Num 0)::r)) i' =
 ALOOKUP ((z,Num 0)::r) i'’ by (irule filtered_slot >> simp [used_def]) >>
 fs [ALOOKUP_def,MEM_FILTER] >> rw [] >> metis_tac []
QED
Theorem lam_scopeJ:
 scopeJ xs ps vs l r (Lam site (SOME i) a) (Lam site (SOME i) b) ⇒
 scopeJ (i::xs) (Sym 9::ps) (w::vs)
 ((i,w)::captures (SOME i) a l) ((i,w)::captures (SOME i) b r) a b
Proof simp [scopeJ_def,prune_def,holds_any] >> metis_tac [lam_visibleJ]
QED
Theorem slot_scopeJ:
 z ≠ i ∧ ¬MEM z (used b) ∧
 scopeJ xs ps vs l r (Lam site (SOME i) a)
 (Local z (Lit (Num 0)) (Lam site (SOME i) (SeqK (Var z) b))) ⇒
 scopeJ (i::xs) (Sym 9::ps) (w::vs)
 ((i,w)::captures (SOME i) a l)
 ((i,w)::captures (SOME i) (SeqK (Var z) b) ((z,Num 0)::r)) a b
Proof simp [scopeJ_def,prune_def,holds_any] >> metis_tac [lam_visibleJ,slot_visibleJ]
QED
Theorem emit_uniqueJ:
 emitVarJ i y a ∧ emitVarJ i y b ⇒ a=b
Proof simp [emitVarJ_def,quoteD_def,enc_def] >> rpt strip_tac >> gvs []
QED
Theorem scoped_variableJ:
 scopeJ xs ps vs l r (Var i) b ∧ MEM i xs ∧ emitVarJ i y b ∧
 acalls [F;T;F;T;F;T] [Sym i;formalsE xs;enc ps] y ⇒
 shapeJ r y b ∧ termJ src dst N l r y (Var i) b
Proof
 simp [scopeJ_def,visibleJ_def,used_def] >> strip_tac >>
 drule_all bindingJ >> strip_tac >> drule RulesETheory.alookup_run >> strip_tac >>
 ‘y=y'’ by metis_tac [Work5Theory.w_unique_call] >>
 ‘emitVarJ i y b'’ by (fs [variableOKJ_def,emitVarJ_def] >> metis_tac []) >>
 ‘b=b'’ by metis_tac [emit_uniqueJ] >>
 fs [variableOKJ_def] >> rpt strip_tac >> gvs [termJ_def,literalJ,variableJ,used_def] >>
 rpt conj_tac >> TRY (irule viewJ >> metis_tac [] >> NO_TAC) >>
 TRY (irule certEnv_value >> simp [leaf_def] >> NO_TAC) >>
 fs [quoteD_def,enc_def] >> irule pure5_leaf >> simp [leaf_def]
QED
Theorem fresh_bodyJ:
 z ≠ i ∧ ¬MEM z (used b) ∧ captures (SOME i) a l ≠ [] ∧
 scopeJ xs ps vs l r (Lam site (SOME i) a)
  (Local z (Lit (Num 0)) (Lam site (SOME i) (SeqK (Var z) b))) ∧
 (∀w l' r'. scopeJ (i::xs) (Sym 9::ps) (w::vs) l' r' a b ⇒ P l' r' a b) ⇒
 absJ (Sym i) P l r (Lam site (SOME i) a)
  (Local z (Lit (Num 0)) (Lam site (SOME i) (SeqK (Var z) b)))
Proof
 strip_tac >> simp [absJ_def] >> metis_tac [slot_scopeJ]
QED
Theorem shared_bodyJ:
 captures (SOME i) a l=[] ∧ captures (SOME i) b r=[] ∧
 scopeJ xs ps vs l r (Lam site (SOME i) a) (Lam site (SOME i) b) ∧
 (∀w l' r'. scopeJ (i::xs) (Sym 9::ps) (w::vs) l' r' a b ⇒ P l' r' a b) ⇒
 absJ (Sym i) P l r (Lam site (SOME i) a) (Lam site (SOME i) b)
Proof
 strip_tac >> simp [absJ_def,absH_def] >> metis_tac [lam_scopeJ]
QED
val _=export_theory();
