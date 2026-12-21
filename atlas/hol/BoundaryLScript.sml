open AllocationDataTheory;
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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open PolicyLTheory LinksLTheory; val _=new_theory "BoundaryL";
Definition linkedL_def:
 linkedL f g pol s = linkJ f g (sourceL pol) (resultL pol s) (traceL pol)
End
Definition literalLamL_def:
 literalLamL site = Lam site (SOME 57) (Var 113)
End
Definition freshL_def:
 freshL site z s = Local z (Lit (Num 0)) (Lam site (SOME 57) (SeqK (Var z) (Lit s)))
End
Definition shapesL_def:
 shapesL f g pol s site dest ⇔
 f (2:num) (enc [Sym 167;pol;Sym 57;Sym 113])=literalLamL site ∧
 g (labelsJ (resultL pol s)) (rootKey s) (bodyL pol s)=dest
End
Theorem memberL:
 shapesL f g pol s site dest ⇒
 netH (linkedL f g pol s) [(113,s);(36,x)] (literalLamL site) [(36,x)] dest
Proof
 simp [shapesL_def,netH_def,graphG_def,linkedL_def,linkJ_def] >> strip_tac >>
 qexistsl_tac [‘[(rootKey s,enc [Sym 36],bodyL pol s,enc [Sym 175;enc [Sym 2];pol;Sym 116])]’,‘2’,‘[quoteD s;Sym 9]’,‘[113;36]’,‘[s;x]’] >>
 fs [srcJ_def,sourceL_def,decodeE,formJ_def,unpack5,unsymJ_def,ALOOKUP_def,prune_def,
       staticD_def,holds_literal,holds_any,rootKey_def,quoteD_def,enc_def,dstJ_def,resultL_def,traceL_def,zipG_def,splitJ_def,argsK_def]
QED
Theorem wrongL:
 ¬certBound p q N [(113,s);(36,x)] (literalLamL site) [(36,x)] (Lam j (SOME 57) (Lit s))
Proof
 simp [literalLamL_def] >> PURE_ONCE_REWRITE_TAC [certBound_cases] >>
 simp [captures_def,used_def,leaf_def] >> PURE_ONCE_REWRITE_TAC [pure5_cases] >> simp [leaf_def]
QED
Theorem noAlignmentL:
 shapesL f g pol s site (Lam j (SOME 57) (Lit s)) ⇒
 let k=linkedL f g pol s in
 specWF (sourceL pol) ∧ specOnline (sourceL pol) s k.rawH k.whyH ∧
 ¬closedBound k.srcH k.dstH (netH k) ∧
 (∃checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedK k (sourceL pol)) checks) ∧
 ∀checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedK k (sourceL pol)) checks ⇒
 ¬EVERY (alignedK k) checks
Proof
 strip_tac >> BETA_TAC >> drule memberL >> strip_tac >>
 mp_tac (Q.SPECL [‘linkedL f g pol s’,‘sourceL pol’,‘s’] driverK) >>
 ‘(linkedL f g pol s).rawH=resultL pol s ∧ (linkedL f g pol s).whyH=traceL pol’ by simp [linkedL_def,linkJ_def] >>
 ‘¬closedBound (linkedL f g pol s).srcH (linkedL f g pol s).dstH (netH (linkedL f g pol s))’ by
 (simp [closedBound_def] >> metis_tac [wrongL]) >>
 simp [wfL,onlineL] >> strip_tac >> metis_tac [graphK,NOT_EVERY]
QED
Theorem fromBodyL:
 shapesL f g pol s site dest ∧
 lowerK (linkedL f g pol s) [113;36] [quoteD s;Sym 9] F (bodyL pol s) (literalLamL site) dest P ⇒
 alignedK (linkedL f g pol s) ((rootKey s,enc [Sym 36],bodyL pol s,c),P)
Proof
 simp [shapesL_def,alignedK_def,linkedL_def,linkJ_def,rootKey_def] >> rpt strip_tac >>
 fs [srcJ_def,sourceL_def,decodeE,formJ_def,unpack5,unsymJ_def,ALOOKUP_def,prune_def,
       staticD_def,rootKey_def,quoteD_def,enc_def,dstJ_def,resultL_def,traceL_def,zipG_def,splitJ_def,argsK_def] >> gvs []
QED
Theorem correctedL:
 shapesL f g pol s site (freshL site z s) ∧ z ≠ 57 ∧
 zipG (resultL pol s) (traceL pol)=SOME (MAP FST checks) ∧
 EVERY (issuedK (linkedL f g pol s) (sourceL pol)) checks ⇒
 EVERY (alignedK (linkedL f g pol s)) checks
Proof
 simp [resultL_def,traceL_def,zipG_def,enc_def,EVERY_MEM] >> rpt strip_tac >>
 PairCases_on ‘e’ >> res_tac >>
 gvs [] >>
 fs [issuedK_def,sourceL_def,decodeE,ALOOKUP_def,rootKey_def,formalsE_def] >> gvs [] >>
 qpat_x_assum ‘proofK _ _ _ _ _ _ _ _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [bodyL_def,enc_def] o ONCE_REWRITE_RULE [proofK_cases]) >> gvs [] >>
 qpat_x_assum ‘proofK _ _ _ _ _ _ _ _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [enc_def] o ONCE_REWRITE_RULE [proofK_cases]) >> gvs [] >>
 PURE_REWRITE_TAC [GSYM rootKey_def,prove(“Cell (Sym 36) Nil=enc [Sym 36]”,simp [enc_def])] >>
 irule fromBodyL >> qexistsl_tac [‘freshL site z s’,‘site’] >> simp [] >>
 simp [bodyL_def,literalLamL_def,freshL_def] >> irule lowerK_fresh >> simp [used_def] >>
 irule lowerK_var >> fs [emitVarJ_def,formalsE_def,enc_def,quoteD_def]
QED
(* A single source occurrence has site 0. The policy token is data, so
   the result is independent of how the importer numbers "shared". *)
Definition fieldL_def:
 fieldL n a = EL n (argsK a)
End
Definition srcLamL_def:
 srcLamL (i:num) e = Lam 0 (SOME (unsymJ (fieldL 2 e))) (Var (unsymJ (fieldL 3 e)))
End
Definition dstLamL_def:
 dstLamL shared (lab:datum -> num) (key:datum) e =
 let pol = fieldL 0 (fieldL 1 (fieldL 1 e));
     j = unsymJ (fieldL 2 e);
     v = fieldL 1 (fieldL 3 e)
 in if pol=shared then Lam 0 (SOME j) (Lit v) else
 Local 0 (Lit (Num 0)) (Lam 0 (SOME j) (SeqK (Var 0) (Lit v)))
End
Theorem policyGapL:
 ∀shared s. let k=linkedL srcLamL (dstLamL shared) shared s in
 specWF (sourceL shared) ∧ specOnline (sourceL shared) s k.rawH k.whyH ∧
 ¬closedBound k.srcH k.dstH (netH k) ∧
 (∃checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedK k (sourceL shared)) checks) ∧
 ∀checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedK k (sourceL shared)) checks ⇒
 ¬EVERY (alignedK k) checks
Proof
 rpt gen_tac >> irule noAlignmentL >> qexistsl_tac [‘0’,‘0’] >>
 simp [shapesL_def,srcLamL_def,dstLamL_def,fieldL_def,argsK_def,unsymJ_def,literalLamL_def,bodyL_def,enc_def,quoteD_def]
QED
Theorem policyFreshL:
 ∀shared pol s. pol ≠ shared ⇒
 let k=linkedL srcLamL (dstLamL shared) pol s in
 specWF (sourceL pol) ∧ specOnline (sourceL pol) s k.rawH k.whyH ∧
 closedBound k.srcH k.dstH (netH k) ∧
 ∃checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedK k (sourceL pol)) checks ∧
 EVERY (alignedK k) checks
Proof
 rpt gen_tac >> strip_tac >> BETA_TAC >>
 qabbrev_tac ‘k=linkedL srcLamL (dstLamL shared) pol s’ >>
 ‘shapesL srcLamL (dstLamL shared) pol s 0 (freshL 0 0 s)’ by
 simp [shapesL_def,srcLamL_def,dstLamL_def,fieldL_def,argsK_def,unsymJ_def,literalLamL_def,freshL_def,bodyL_def,enc_def,quoteD_def] >>
 ‘k.rawH=resultL pol s ∧ k.whyH=traceL pol’ by simp [Abbr‘k’,linkedL_def,linkJ_def] >>
 mp_tac (Q.SPECL [‘k’,‘sourceL pol’,‘s’] driverK) >>
 simp [wfL,onlineL] >> strip_tac >>
 ‘EVERY (alignedK k) checks’ by
 (unabbrev_all_tac >> metis_tac [correctedL,DECIDE “(0:num) ≠ 57”]) >>
 metis_tac [dischargeK]
QED
val _=export_theory();
