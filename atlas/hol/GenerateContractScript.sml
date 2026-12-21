open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

val _=new_theory "GenerateContract";
(* The last index permits omission only when true. *)
Inductive derivesC:
[~var:] ALOOKUP ctx i = SOME k ⇒ derivesC ctx (Var i) k T
[~lit:] derivesC ctx (Lit x) (ExactV x) T
[~pair:] derivesC ctx a p u ∧ derivesC ctx b q v ⇒
 derivesC ctx (Prim ConsK (More a (More b (Lit Nil)))) (PairV p q) (u ∧ v)
[~more:] derivesC ctx a p u ∧ derivesC ctx b q v ⇒
 derivesC ctx (More a b) (PairV p q) (u ∧ v)
[~effect:] derivesC ctx a p u ⇒ derivesC ctx (Prim PerformK (More a (Lit Nil))) AnyV F
[~left:] derivesC ctx a (PairV p q) u ⇒ derivesC ctx (Prim HdK (More a (Lit Nil))) p u
[~right:] derivesC ctx a (PairV p q) u ⇒ derivesC ctx (Prim TlK (More a (Lit Nil))) q u
[~weaken:] derivesC ctx a p u ⇒ derivesC ctx a AnyV u
End
Theorem proof_exists:
 ∀ctx a p u. derivesC ctx a p u ⇒ ∃pf. checkC ctx a p pf ∧ (quietC pf ⇔ u)
Proof
 gen_tac >> ho_match_mp_tac (Q.SPEC ‘ctx’ derivesC_ind) >> rpt strip_tac
 >| [
 qexists_tac ‘UseC i p’, qexists_tac ‘GiveC x’, qexists_tac ‘BuildC T pf pf'’,
 qexists_tac ‘BuildC F pf pf'’, qexists_tac ‘EventC pf’, qexists_tac ‘ProjectC T p q pf’,
 qexists_tac ‘ProjectC F p p' pf’, qexists_tac ‘WeakenC pf’] >>
 gvs [checkC_def,validC_def,codeC_def,resultC_def,quietC_def]
QED

Theorem retainedC:
 ∀pf. cert6 p q N l (codeC pf) l (codeC pf)
Proof
 Induct >> simp [codeC_def] >> rpt gen_tac >> TRY (Cases_on ‘b’ >> simp []) >>
 REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC,irule cert6_prim,
 irule cert6_pair,irule cert6_value,conj_tac]) >> simp [leaf_def]
QED
Theorem general_call:
 derivesC ctx arg k u ∧ contextC ctx l ∧
 derivesC [(i,k)] body (ExactV v) T ∧ legalC [(i,k)] stack ∧ coveredC [(i,k)] body ⇒
 ∃pf bodypf. sealC [(i,k)] stack body v bodypf ∧
 passC [(f,[i],srcC stack body)] [(g,[j],dstC stack (Lit v))] N
 l f (More arg (Lit Nil)) l g (More arg (Lit Nil)) ctx (PairV k (ExactV Nil)) pf
Proof
 strip_tac >>
 ‘∃bodypf. sealC [(i,k)] stack body v bodypf’ by
 (simp [sealC_def] >> metis_tac [proof_exists]) >>
 ‘∃pf. checkC ctx (More arg (Lit Nil)) (PairV k (ExactV Nil)) pf’ by
 (metis_tac [proof_exists,derivesC_more,derivesC_lit]) >>
 qexistsl_tac [‘pf’,‘bodypf’] >> simp [passC_def,ALOOKUP_def] >> conj_tac
 >- metis_tac [checkC_def,retainedC] >>
 simp [satC_def] >> rpt strip_tac >> gvs [argsK_def] >>
 irule captureC >> qexistsl_tac [‘[(i,k)]’,‘bodypf’] >> simp [] >>
 rw [contextC_def,ALOOKUP_def] >> BasicProvers.every_case_tac >> gvs []
QED
val _=export_theory();

