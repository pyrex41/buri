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
val _=new_theory "InductH";
Theorem edge_columnsH:
 orderedEdgeE name (enc vals) (edgeD name ps vals why) ⇒ LIST_REL literalOnlyE vals ps
Proof simp [orderedEdgeE_def,edgeD_def] >> metis_tac []
QED
Theorem doubleH:
 argsH p q N l r ys (More f (More x (Lit Nil))) (More g (More z (Lit Nil))) ⇒
 certPlus p q N l f r g ∧ certPlus p q N l x r z
Proof simp [Once argsH_cases] >> simp [Once argsH_cases,termH_def] >> metis_tac []
QED
val chooseT = SIMP_RULE (srw_ss()) [] (Q.INST [‘test’|->‘T’] certPlus_chosen);
val chooseF = SIMP_RULE (srw_ss()) [] (Q.INST [‘test’|->‘F’] certPlus_chosen);
Theorem inductH:
 ∀m x vs ps h p y c P. proofH k m x vs ps h p y c P ⇒
 ∀l r a b. P l r a b ⇒
 if m then argsH k.srcH k.dstH (netH k) l r y a b
 else termH k.srcH k.dstH (netH k) l r y a b
Proof
 ho_match_mp_tac (Q.SPEC ‘k’ proofH_ind) >> rpt conj_tac >| [
 (simp [termH_def,quoteD_def,enc_def] >> metis_tac [certPlus_value,pure5_leaf,leaf_def]),
 (simp [termH_def] >> metis_tac [certPlus_value,pure5_leaf]),
 (simp [absH_def,termH_def,quoteD_def,enc_def] >> rpt strip_tac >> gvs [] >>
 irule certPlus_lambda >> metis_tac []),
 (simp [termH_def,quoteD_def,enc_def] >> rpt strip_tac >> gvs [] >>
 irule certPlus_prim >> irule certPlus_pair >> metis_tac [certPlus_value,leaf_def]),
 (simp [termH_def,quoteD_def,enc_def] >> metis_tac [chooseT,pure5_yes]),
 (simp [termH_def,quoteD_def,enc_def] >> metis_tac [chooseF,pure5_no]),
 (simp [termH_def,quoteD_def,enc_def] >> metis_tac [certPlus_branch]),
 (simp [callH_def,termH_def,netH_def] >> rpt strip_tac >> gvs [] >>
 TRY (fs [edgeD_def,quoteD_def,enc_def] >> NO_TAC) >>
 irule dispatchH >> metis_tac [edge_columnsH]),
 (simp [opH_def,termH_def] >> rpt strip_tac >> gvs [quoteD_def,enc_def] >>
 metis_tac [pure5_leaf,leaf_def,certPlus_computed,certPlus_prim,args_certH,doubleH,certPlus_seq,certPlus_invoke]),
 simp [argsH_nil], (simp [] >> metis_tac [argsH_cons])]
QED
val _=export_theory();
