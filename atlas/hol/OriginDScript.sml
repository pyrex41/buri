open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open Link6Theory RegistryDTheory Sites5Theory RawTheory ActiveKeysTheory LocalShapeTheory RowsShapeTheory GraphShapeTheory CompleteShapeTheory Work5Theory AllocationKeysTheory OnlineContractTheory ContractDriverTheory;
val _=new_theory "OriginD";
Datatype:
 walkD = NodeD | ArgsD | SkipKeyD | ActualsD | SkipViewD
End
(* Never walk data, a key, or an abstract view pattern as code. *)
Definition liveD_def:
 (liveD mode (Cell a b) =
  case mode of
   NodeD => if a = Sym 8 then [] else top6 (Cell a b) ++
    liveD (if a = Sym 39 then SkipKeyD else if a = Sym 38 then SkipViewD else ArgsD) b
  | ArgsD => liveD NodeD a ++ liveD ArgsD b
  | SkipKeyD => liveD ActualsD b
  | ActualsD => liveD ArgsD a
  | SkipViewD => liveD ArgsD b) ∧
 (liveD mode atom = [])
End
Theorem live_subset:
 ∀v mode path. MEM path (liveD mode v) ⇒ MEM path (sites6 v)
Proof
 Induct >> simp [liveD_def,sites6_def] >> Cases >> simp [liveD_def] >>
 rpt strip_tac >> BasicProvers.every_case_tac >> gvs [] >> metis_tac []
QED
Theorem quoted_dataD:
 liveD NodeD (quoteD (enc [Sym 167;quoteD (enc [pol;path]);Sym i;b])) = [] ∧
 MEM path (sites6 (quoteD (enc [Sym 167;quoteD (enc [pol;path]);Sym i;b])))
Proof
 simp [quoteD_def,liveD_def,sites6_def,enc_def,top6_def]
QED
Theorem surface_pathsD:
 ∀z u y c. surfaceS z u y c ⇒ liveD NodeD y = pathsS z u
Proof
 ho_match_mp_tac surfaceS_ind >> simp [liveD_def,pathsS_def,enc_def,quoteD_def,top6_def]
QED
Theorem graph_pathsD:
 wfS p ⇒ ∃g d out.
 (∀z. acalls [F;F;F;F;F] [enc (programS p);s] z ⇔
 z = enc [rootKey s;recordsD formS g out;certs5 d out]) ∧
 (∀k h. MEM (k,h) out ⇒
   liveD NodeD (g k h) = pathsS (enc [Sym (idS k)]) (THE (ALOOKUP p (idS k)))) ∧
 (∀k h path. MEM (k,h) out ∧ MEM path (liveD NodeD (g k h)) ⇒
   INDEX_OF path (registry6 g out) = SOME (idsD (registry6 g out) path)) ∧
 uniqueSites (idsD (registry6 g out))
Proof
 strip_tac >> drule actual_graphS >> disch_then (qspec_then ‘s’ strip_assume_tac) >>
 qexistsl_tac [‘g’,‘d’,‘out’] >> simp [uniqueD] >>
 rpt conj_tac >> TRY (metis_tac [] >> NO_TAC) >>
 TRY (fs [rowS_def] >> metis_tac [surface_pathsD] >> NO_TAC) >>
 metis_tac [registeredD,member6,live_subset]
QED
Theorem chain_pathsD:
 ∀xs n. liveD NodeD (residualC n xs s) =
 MAP originC (GENLIST (λj. n+j) (LENGTH xs))
Proof
 Induct >> simp [liveD_def,residualC_def,quoteD_def,top6_def,enc_def,GENLIST_CONS,combinTheory.o_DEF,ADD_CLAUSES,ADD_COMM] >> gen_tac >> AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM,ADD_COMM]
QED

Theorem emitted_originD:
 MEM (k,h) out ∧ MEM path (liveD NodeD (g k h)) ⇒
 INDEX_OF path (registry6 g out) = SOME (idsD (registry6 g out) path)
Proof metis_tac [member6,registeredD,live_subset]
QED
Theorem key_identityD:
 MEM (k,h) out ∧ MEM path (liveD NodeD (g k h)) ∧
 MEM (j,t) out ∧ MEM other (liveD NodeD (g j t)) ⇒
 (FST (allocate (idsD (registry6 g out)) (Shared path) a w) =
  FST (allocate (idsD (registry6 g out)) (Shared other) b u) ⇔ path = other)
Proof metis_tac [shared_stable,shared_separate,uniqueD]
QED
Theorem chain_onlineD:
 ¬MEM 57 xs ⇒ ∃y c.
 (∀out. acalls [F;F;F;F;F] [programC (rawC xs);s] out ⇔ out = outputC s y c) ∧
 liveD NodeD y = MAP originC (GENLIST (λj. j) (LENGTH xs)) ∧
 ALL_DISTINCT (liveD NodeD y)
Proof
 strip_tac >> qexistsl_tac [‘residualC 0 xs s’,‘trailC 0 xs’] >>
 simp [onlineC,chain_pathsD,MAP_GENLIST,combinTheory.o_DEF,ALL_DISTINCT_GENLIST,sitesC]
QED
val _=export_theory();



