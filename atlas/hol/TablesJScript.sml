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
val _=new_theory "TablesJ";
Definition rankJ_def:
 (rankJ [] (k:datum) = 0) ∧
 (rankJ (x::xs) k = if x=k then 0 else SUC (rankJ xs k))
End
Theorem injectJ:
 ∀ks a b. MEM a ks ∧ MEM b ks ∧ rankJ ks a=rankJ ks b ⇒ a=b
Proof
 Induct >> simp [rankJ_def] >> rpt gen_tac >> rw [] >> metis_tac []
QED
Definition unsymJ_def:
 (unsymJ (Sym i) = i) ∧ (unsymJ x = 0)
End
Definition formJ_def:
 formJ vs = MAP unsymJ (argsK vs)
End
Definition srcJ_def:
 srcJ (lower:num -> datum -> expr) p =
 MAP (λ(i,v,e). (i,formJ v,lower i e)) (defsE p)
End
Definition splitJ_def:
 (splitJ (Cell k (Cell v (Cell y Nil))) = (k,v,y)) ∧
 (splitJ x = (Nil,Nil,Nil))
End
Definition labelsJ_def:
 labelsJ r = rankJ (MAP (FST o splitJ) (argsK r))
End
Definition dstJ_def:
 dstJ (lower:(datum -> num) -> datum -> datum -> expr) r =
 MAP (λrow. let (k,v,y)=splitJ row in (labelsJ r k,formJ v,lower (labelsJ r) k y)) (argsK r)
End
Definition linkJ_def:
 linkJ f g p r d = <|srcH:=srcJ f p; dstH:=dstJ g r;
 idsH:=(λi ps. labelsJ r (enc [Sym i;enc ps])); rawH:=r; whyH:=d|>
End
Theorem formalsJ:
 formJ (formalsE xs)=xs
Proof simp [formJ_def,formalsE_def,unpack5,MAP_MAP_o] >> Induct_on ‘xs’ >> simp [unsymJ_def]
QED
Theorem prunedJ:
 ∀ps xs. formJ (enc (prune ps (MAP Sym xs)))=prune ps xs
Proof
 simp [formJ_def,unpack5] >> Induct >> Cases_on ‘xs’ >> simp [prune_def] >>
 rw [] >> simp [unsymJ_def]
QED
Theorem sourceJ:
 ∀ds. ALOOKUP ds i=SOME (formalsE xs,e) ⇒
 ALOOKUP (MAP (λ(j,v,u). (j,formJ v,f j u)) ds) i=SOME (xs,f i e)
Proof
 Induct >> simp [] >> gen_tac >> PairCases_on ‘h’ >> simp [ALOOKUP_def] >>
 rw [] >> gvs [formalsJ]
QED
Theorem ranksJ:
 labelsJ (bodiesI recs) = rankJ (MAP FST recs)
Proof
 simp [labelsJ_def,bodiesI_def,unpack5,MAP_MAP_o] >>
 AP_TERM_TAC >> Induct_on ‘recs’ >> simp [] >> gen_tac >> PairCases_on ‘h’ >>
 simp [splitJ_def,rowD_def]
QED
Definition entriesJ_def:
 entriesJ label g (recs:(datum # datum # datum # datum) list) =
 MAP (λ(k,v,y,c). (label k,formJ v,g label k y)) recs
End
Theorem entries_eqJ:
 dstJ g (bodiesI recs)=entriesJ (labelsJ (bodiesI recs)) g recs
Proof
 simp [dstJ_def,bodiesI_def,unpack5,MAP_MAP_o,entriesJ_def] >>
 irule MAP_CONG >> simp [] >> rpt gen_tac >> PairCases_on ‘x’ >> simp [rowD_def,splitJ_def]
QED
Theorem uniqueJ:
 ∀recs. ALL_DISTINCT (MAP FST recs) ∧
 (∀a b. MEM a (MAP FST recs) ∧ MEM b (MAP FST recs) ∧ label a=label b ⇒ a=b) ⇒
 ALL_DISTINCT (MAP FST (entriesJ label g recs))
Proof
 rpt strip_tac >>
 ‘MAP FST (entriesJ label g recs) = MAP label (MAP FST recs)’ by
 (simp [entriesJ_def,MAP_MAP_o] >> irule MAP_CONG >> simp [] >>
 rpt gen_tac >> PairCases_on ‘x’ >> simp []) >>
 simp [] >> irule ALL_DISTINCT_MAP_INJ >> simp []
QED
Theorem targetJ:
 ALL_DISTINCT (MAP FST recs) ∧ MEM (k,v,y,c) recs ⇒
 ALOOKUP (dstJ g (bodiesI recs)) (labelsJ (bodiesI recs) k)=
 SOME (formJ v,g (labelsJ (bodiesI recs)) k y)
Proof
 simp [entries_eqJ,ranksJ] >> strip_tac >> irule ALOOKUP_ALL_DISTINCT_MEM >> conj_tac
 >- (irule uniqueJ >> metis_tac [injectJ]) >>
 simp [entriesJ_def,MEM_MAP] >> qexists_tac ‘(k,v,y,c)’ >> simp []
QED
val _=export_theory();
