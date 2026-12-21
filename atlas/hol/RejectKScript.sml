open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory Gap5Theory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
open RejectHTheory ContextualJTheory ContextHTheory;
val _=new_theory "RejectK";
Definition projectK_def:
 projectK i = Prim HdK (More (Var i) (Lit Nil))
End
Theorem badK:
 ¬certEnv p q N [(57,Cell Nil Nil);(58,t)] headH r (Lit s)
Proof
 ‘∀v. ¬pure5 [(57,Cell Nil Nil);(58,t)] headH v’ by
 (gen_tac >> simp [headH_def,pickBody_def] >>
  NTAC 5 (PURE_ONCE_REWRITE_TAC [pure5_cases] >> simp [leaf_def,ALOOKUP_def,argsK_def,stepK_def,liftK_def,headD_def,ret_def,fail_def])) >>
 simp [headH_def] >> PURE_ONCE_REWRITE_TAC [certEnv_cases] >> fs [headH_def,leaf_def]
QED
Theorem loseK:
 plan6 l ps (More (packet a) (More u (Lit Nil))) (More (packet (projectK i)) (Lit Nil)) obs ⇒
 ∃t. LIST_REL fits6 ps [Cell Nil Nil;t] ∧
 (∀r. satC (inferEnvH r (More (packet (projectK i)) (Lit Nil))) (enc (prune ps [Cell Nil Nil;t]))) ∧
 satC (inferG (More (packet (projectK i)) (Lit Nil))) (enc (prune ps [Cell Nil Nil;t]))
Proof
 PURE_ONCE_REWRITE_TAC [plan6_cases] >> simp [impure_packet] >>
 rpt strip_tac >> gvs [] >>
 qpat_x_assum ‘plan6 _ _ _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [plan6_cases]) >> gvs [] >>
 qpat_x_assum ‘plan6 _ _ _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [plan6_cases]) >> gvs [] >>
 simp [fits6_def,prune_def,packet_def,eff6_def,projectK_def,inferEnvH_def,inferG_def,satC_def,enc_def] >> simp [staticD_def,quoteD_def,enc_def]
QED
Theorem gapK:
 ALOOKUP p i = SOME ([57;58],headH) ∧ ALOOKUP q j = SOME ([57],Lit s) ∧
 closedEnv p q N ⇒
 ¬certEnv p q N l (Named i (More (packet a) (More (foldedG s) (Lit Nil)))) r
                (Named j (More (packet (projectK v)) (Lit Nil)))
Proof
 ‘∀z. ¬pure5 l (More (packet a) (More (foldedG s) (Lit Nil))) z’ by
 (gen_tac >> PURE_ONCE_REWRITE_TAC [pure5_cases] >> simp [leaf_def,impure_packet]) >>
 strip_tac >> PURE_ONCE_REWRITE_TAC [certEnv_cases] >>
 simp [no_checkG,leaf_def,named_impure,prove(“leaf l (packet a) = NONE”,simp [packet_def,leaf_def])] >>
 rpt strip_tac >> gvs [closedEnv_def] >>
 Cases_on ‘plan6 l ps (More (packet a) (More (foldedG s) (Lit Nil))) (More (packet (projectK v)) (Lit Nil)) obs’ >> simp [] >>
 drule loseK >> strip_tac >> disj2_tac >> qexists_tac ‘[Cell Nil Nil;t]’ >> simp [] >> metis_tac [badK]
QED
val _=export_theory();


