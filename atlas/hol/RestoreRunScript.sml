open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

open OrderedTheory ArgumentsTheory SearchATheory ProverATheory;
val _=new_theory "RestoreRun";
Definition spineClaim_def:
 (spineClaim [] = ExactV Nil) ∧
 (spineClaim (k::ks) = PairV k (spineClaim ks))
End
Theorem spine_shape:
 ∀ks vs. satC (spineClaim ks) (enc vs) ⇒ specFits (MAP keyC ks) vs
Proof
 simp [specFits_def] >> Induct >> Cases_on ‘vs’ >>
 simp [enc_def,satC_def,spineClaim_def] >> metis_tac [matches_key]
QED
Theorem reconstruct_result:
 checkC ctx e (spineClaim ks) pf ∧ contextC ctx l ∧ evalK p n l e w = (OK v,t) ∧
 values6 (MAP keyC ks) v u ⇒
 ∃vs. v = enc vs ∧ specFits (MAP keyC ks) vs ∧
 u = enc (specRetain (MAP keyC ks) vs) ∧
 specRelatedEnv (MAP keyC ks) vs (specRestore (MAP keyC ks) (specRetain (MAP keyC ks) vs))
Proof
 rw [values6_def] >> qexists_tac ‘vs’ >> simp [specRetain_def] >>
 metis_tac [specRetain_def,argument_reconstruction,checker_sound,spine_shape]
QED
Theorem restore_execution:
 specPrunable (p,q,N) (MAP keyC ks) args (l,r) ∧
 derivesC ctx (spineA (MAP FST args)) (spineClaim ks) quiet ∧ contextC ctx l ∧
 worlds (certB p q N) w t ∧ evalK p n l (spineA (MAP FST args)) w = (OK v,h) ⇒
 ∃vs m h2. v = enc vs ∧ specFits (MAP keyC ks) vs ∧
 restore (MAP keyC ks) (prune (MAP keyC ks) vs) = SOME vs ∧
 worlds (certB p q N) h h2 ∧
 ∀k. m ≤ k ⇒ evalK q k r (specPrune (MAP keyC ks) args) t =
      (OK (enc (prune (MAP keyC ks) vs)),h2)
Proof
 strip_tac >> drule pruning_preserves_observations >>
 simp [specSameOrderedRun_def,vec_def,follows_def] >>
 disch_then (qspecl_then [‘w’,‘t’,‘n’] mp_tac) >> simp [] >>
 strip_tac >> PairCases_on ‘y’ >> Cases_on ‘y0’ >> gvs [ans6_def,values6_def] >>
 ‘specFits (MAP keyC ks) vs’ by metis_tac [checker_sound,spine_shape,synth_complete] >>
 qexistsl_tac [‘m’,‘y1’] >> simp [restore_exact] >> metis_tac [specFits_def]
QED
val _=export_theory();

