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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open AllocationIRTheory pred_setTheory; open NamesMTheory; val _=new_theory "WalkM";
(* A forward list is the reverse of the Shen cons accumulator. *)
Definition padM_def:
 (padM 0 e=e) ∧ (padM (SUC n) e=enc [Sym 134;quoteD (Num 0);padM n e])
End
Definition closureM_def:
 closureM pol i e=enc [Sym 167;pol;Sym i;e]
End
Definition walkM_def:
 (walkM site names sh fr T Nil vs n = (Nil,n,[])) ∧
 (walkM site names sh fr T (Cell a b) vs n =
   let (x,j,ds)=walkM site names sh fr F a vs n;
       (y,k,es)=walkM site names sh fr T b vs j
   in (Cell x y,k,ds++es)) ∧
 (walkM site names sh fr F (Cell (Sym 8) rest) vs n = (Cell (Sym 8) rest,n,[])) ∧
 (walkM site names sh fr F (Cell (Sym 42) (Cell (Sym i) (Cell b Nil))) vs n =
   if capturesM vs (enc [Sym 42;Sym i;b]) then
    let (y,k,ds)=walkM site names sh fr F b (i::vs) n in (closureM fr i y,k,ds)
   else
    let j=nextM site names n;
        (y,k,ds)=walkM site names sh fr F b [i] (SUC j)
    in (enc [Sym 5;Sym (site j)],k,ds++[(site j,Nil,padM 16 (closureM sh i y))])) ∧
 (walkM site names sh fr F (Cell tag args) vs n =
   let (y,k,ds)=walkM site names sh fr T args vs n in (Cell tag y,k,ds)) ∧
 (walkM site names sh fr F (Sym i) vs n = (Sym i,n,[]))
End
Inductive inputM:
[~var:] inputM F (Sym i)
[~lit:] inputM F (enc [Sym 8;z])
[~fn:] inputM F b ⇒ inputM F (enc [Sym 42;Sym i;b])
[~call:] inputM T args ⇒ inputM F (Cell (Sym 5) (Cell (Sym i) args))
[~op:] j ≠ 8 ∧ j ≠ 5 ∧ j ≠ 42 ∧ j ≠ 167 ∧ inputM T args ⇒ inputM F (Cell (Sym j) args)
[~nil:] inputM T Nil
[~more:] inputM F x ∧ inputM T xs ⇒ inputM T (Cell x xs)
End
Definition occursM_def:
 (occursM v T Nil ⇔ F) ∧
 (occursM v T (Cell a b) ⇔ occursM v F a ∨ occursM v T b) ∧
 (occursM v F (Cell (Sym 8) rest) ⇔ F) ∧
 (occursM v F (Cell (Sym 167) (Cell pol (Cell (Sym x) (Cell a Nil)))) ⇔ x ≠ v ∧ occursM v F a) ∧
 (occursM v F (Cell (Sym 5) (Cell f args)) ⇔ occursM v T args) ∧
 (occursM v F (Cell tag args) ⇔ occursM v T args) ∧
 (occursM v F (Sym x) ⇔ v=x)
End
Inductive checkedM:
[~var:] checkedM sh fr F (Sym i)
[~lit:] checkedM sh fr F (enc [Sym 8;z])
[~fn:] checkedM sh fr F b ∧ pol=(if ∃v. v ≠ i ∧ occursM v F b then fr else sh) ⇒
 checkedM sh fr F (closureM pol i b)
[~call:] checkedM sh fr T args ⇒ checkedM sh fr F (Cell (Sym 5) (Cell (Sym i) args))
[~op:] j ≠ 8 ∧ j ≠ 5 ∧ j ≠ 42 ∧ j ≠ 167 ∧ checkedM sh fr T args ⇒ checkedM sh fr F (Cell (Sym j) args)
[~nil:] checkedM sh fr T Nil
[~more:] checkedM sh fr F a ∧ checkedM sh fr T b ⇒ checkedM sh fr T (Cell a b)
End
Definition liftedM_def:
 liftedM sh fr (f:num,vs,b) ⇔ vs=Nil ∧ checkedM sh fr F b ∧ ∀v. ¬occursM v F b
End
Definition goodM_def:
 goodM sh fr m e (y,k:num,ds) ⇔ checkedM sh fr m y ∧
 (∀v. occursM v m y ⇔ freeM v m e) ∧ EVERY (liftedM sh fr) ds
End
Theorem padCheckedM:
 ∀n. checkedM sh fr F y ⇒ checkedM sh fr F (padM n y)
Proof
 Induct >> simp [padM_def] >> strip_tac >>
 PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule checkedM_op >>
 simp [enc_def,checkedM_more,checkedM_nil,quoteD_def,REWRITE_RULE [enc_def] checkedM_lit]
QED
Theorem padFreeM:
 ∀n. occursM v F (padM n y) ⇔ occursM v F y
Proof Induct >> simp [padM_def,occursM_def,enc_def,quoteD_def]
QED
Theorem scanM:
 ∀vs. capturesM vs e ⇔ ∃x. MEM x vs ∧ freeM x F e
Proof Induct >> simp [capturesM_def] >> metis_tac []
QED
Theorem bodyM:
 (∀v. freeM v F (enc [Sym 42;Sym i;b]) ⇒ MEM v vs) ⇒
 (∀v. freeM v F b ⇒ MEM v (i::vs)) ∧
 (capturesM vs (enc [Sym 42;Sym i;b]) ⇔ ∃v. v ≠ i ∧ freeM v F b) ∧
 (¬capturesM vs (enc [Sym 42;Sym i;b]) ⇒ ∀v. freeM v F b ⇒ MEM v [i])
Proof simp [scanM,enc_def,freeM_def] >> metis_tac []
QED
Theorem closureFreeM:
 occursM v F (closureM pol i e) ⇔ v ≠ i ∧ occursM v F e
Proof simp [occursM_def,closureM_def,enc_def] >> metis_tac []
QED
Theorem lambdaM:
 (∀vs n. (∀v. freeM v F b ⇒ MEM v vs) ⇒ goodM sh fr F b (walkM site names sh fr F b vs n)) ∧
 (∀v. freeM v F (enc [Sym 42;Sym i;b]) ⇒ MEM v vs) ⇒
 goodM sh fr F (enc [Sym 42;Sym i;b]) (walkM site names sh fr F (enc [Sym 42;Sym i;b]) vs n)
Proof
 strip_tac >> drule bodyM >> strip_tac >>
 PURE_REWRITE_TAC [enc_def, List.nth(CONJUNCTS walkM_def,3)] >>
 Cases_on ‘capturesM vs (Cell (Sym 42) (Cell (Sym i) (Cell b Nil)))’ >> fs [enc_def] >>
 pairarg_tac >> fs [] >>
 ‘goodM sh fr F b (y,k,ds)’ by metis_tac [MEM] >>
 fs [goodM_def,freeM_def,closureFreeM,liftedM_def,padFreeM,occursM_def,enc_def,checkedM_call,checkedM_nil] >>
 rpt conj_tac >> TRY (irule padCheckedM) >> TRY (irule checkedM_fn >> simp []) >> metis_tac []
QED
Theorem operatorM:
 j ≠ 8 ∧ j ≠ 5 ∧ j ≠ 42 ∧ j ≠ 167 ⇒
 (walkM site names sh fr F (Cell (Sym j) args) vs n =
   let (y,k,ds)=walkM site names sh fr T args vs n in (Cell (Sym j) y,k,ds)) ∧
 (freeM v F (Cell (Sym j) args) ⇔ freeM v T args) ∧
 (occursM v F (Cell (Sym j) args) ⇔ occursM v T args)
Proof strip_tac >> simp [Once walkM_def,Once freeM_def,Once occursM_def]
QED
Theorem callWalkM:
 walkM site names sh fr F (Cell (Sym 5) (Cell (Sym i) args)) vs n =
 let (y,k,ds)=walkM site names sh fr T args vs n in (Cell (Sym 5) (Cell (Sym i) y),k,ds)
Proof simp [Once walkM_def] >> simp [Once walkM_def] >> simp [Once walkM_def] >> rpt (pairarg_tac >> fs []) >> gvs []
QED
val [wNil,wCons,wQuote] = List.take(CONJUNCTS walkM_def,3);
val wVar=List.last(CONJUNCTS walkM_def);
Theorem classifyM:
 ∀m e. inputM m e ⇒ ∀vs n. (∀v. freeM v m e ⇒ MEM v vs) ⇒
 goodM sh fr m e (walkM site names sh fr m e vs n)
Proof
 ho_match_mp_tac inputM_ind >> rpt conj_tac >> rpt gen_tac
 >- simp [wVar,goodM_def,checkedM_var,occursM_def,freeM_def]
 >- simp [enc_def,wQuote,goodM_def,REWRITE_RULE [enc_def] checkedM_lit,occursM_def,freeM_def]
 >- metis_tac [lambdaM]
 >- (simp [freeM_def,callWalkM] >> rpt strip_tac >> pairarg_tac >> fs [] >>
     ‘goodM sh fr T e (y,k,ds)’ by metis_tac [] >> fs [goodM_def,checkedM_call,occursM_def,freeM_def])
 >- (strip_tac >> simp [operatorM] >> rpt strip_tac >> pairarg_tac >> fs [] >>
     ‘goodM sh fr T e (y,k,ds)’ by metis_tac [] >> fs [goodM_def,checkedM_op,operatorM])
 >- simp [wNil,goodM_def,checkedM_nil,occursM_def,freeM_def]
 >> simp [wCons,freeM_def] >> rpt strip_tac >> rpt (pairarg_tac >> fs []) >> fs [goodM_def,checkedM_more,occursM_def,freeM_def]
 >> ‘goodM sh fr F e (x,j,ds) ∧ goodM sh fr T e' (y,k,es)’ by metis_tac [] >> fs [goodM_def,checkedM_more]
QED
Definition defsM_def:
 (defsM site names sh fr [] n = ([],n,[])) ∧
 (defsM site names sh fr ((f:num,vs:num list,e)::rest) n =
   let (y,j,ds)=walkM site names sh fr F e vs n;
       (ys,k,es)=defsM site names sh fr rest j
   in ((f,enc (MAP Sym vs),y)::ys,k,ds++es))
End
Definition programM_def:
 programM site sh fr ds =
 let (ys,k,lifts)=defsM site (MAP FST ds) sh fr ds 0 in ys++lifts
End
Definition scopedM_def:
 scopedM (f:num,vs,e) ⇔ inputM F e ∧ ∀v. freeM v F e ⇒ MEM v vs
End
Definition rowM_def:
 rowM sh fr (f:num,vs:datum,e) ⇔ checkedM sh fr F e
End
Theorem defsCheckedM:
 ∀ds n ys k lifts. EVERY scopedM ds ∧ defsM site names sh fr ds n=(ys,k,lifts) ⇒
 EVERY (rowM sh fr) ys ∧ EVERY (liftedM sh fr) lifts ∧ MAP FST ys=MAP FST ds
Proof
 Induct >> simp [defsM_def] >> gen_tac >> PairCases_on ‘h’ >> simp [defsM_def,scopedM_def] >>
 rpt gen_tac >> rpt (pairarg_tac >> fs []) >> strip_tac >> gvs [rowM_def] >> res_tac >>
 drule classifyM >> disch_then (qspecl_then [‘site’,‘sh’,‘names’,‘fr’,‘h1’,‘n’] mp_tac) >> simp [goodM_def]
QED
Theorem checkedProgramM:
 EVERY scopedM ds ⇒ EVERY (rowM sh fr) (programM site sh fr ds)
Proof
 simp [programM_def] >> strip_tac >> pairarg_tac >> drule_all defsCheckedM >>
 simp [EVERY_MEM] >> rpt strip_tac >> res_tac >> PairCases_on ‘e’ >> fs [rowM_def,liftedM_def]
QED
Definition rangeM_def:
 rangeM (site:num -> num) names n (y:'a,k,ds:(num # datum # datum) list) ⇔
 n ≤ k ∧ ALL_DISTINCT (MAP FST ds) ∧
 ∀f. MEM f (MAP FST ds) ⇒ ¬MEM f names ∧ ∃j. n ≤ j ∧ j < k ∧ f=site j
End
Theorem appendM:
 distinctM site ∧ rangeM site names n (a,j,ds) ∧ rangeM site names j (b,k,es) ⇒
 rangeM site names n (c,k,ds++es)
Proof
 simp [rangeM_def,ALL_DISTINCT_APPEND,distinctM_def] >> rpt strip_tac >>
 res_tac >> gvs [] >> TRY decide_tac >> TRY (res_tac >> decide_tac >> NO_TAC) >> qexists_tac ‘j'’ >> simp [] >> decide_tac
QED
Theorem reserveM:
 distinctM site ∧ rangeM site names (SUC (nextM site names n)) (y:datum,k,ds) ⇒
 rangeM site names n (a:datum,k,ds++[(site (nextM site names n),Nil,b)])
Proof
 strip_tac >> drule firstM >> disch_then (qspecl_then [‘names’,‘n’] strip_assume_tac) >>
 fs [rangeM_def,distinctM_def,ALL_DISTINCT_APPEND] >> rpt strip_tac >> gvs [] >>
 TRY (res_tac >> gvs [] >> decide_tac) >> res_tac >> gvs [] >> TRY (res_tac >> decide_tac >> NO_TAC) >>
 FIRST [qexists_tac ‘j’ >> simp [] >> decide_tac >> NO_TAC,qexists_tac ‘nextM site names n’ >> simp [] >> decide_tac]
QED
Theorem walkRangeM:
 distinctM site ⇒ ∀m e. inputM m e ⇒ ∀vs n. rangeM site names n (walkM site names sh fr m e vs n)
Proof
 strip_tac >> ho_match_mp_tac inputM_ind >> rpt conj_tac >> rpt gen_tac
 >- simp [wVar,rangeM_def]
 >- simp [enc_def,wQuote,rangeM_def]
 >- (strip_tac >> rpt gen_tac >> PURE_REWRITE_TAC [enc_def,List.nth(CONJUNCTS walkM_def,3)] >>
     IF_CASES_TAC >> simp [] >> pairarg_tac >> fs [] >>
     FIRST [ (qpat_x_assum ‘∀vs n. rangeM _ _ _ _’ (qspecl_then [‘i::vs’,‘n’] mp_tac) >> simp [rangeM_def] >> NO_TAC),
       (qpat_x_assum ‘∀vs n. rangeM _ _ _ _’ (qspecl_then [‘[i]’,‘SUC (nextM site names n)’] mp_tac) >> simp [] >> strip_tac >> drule_all reserveM >> disch_then (fn th=> REWRITE_TAC [th])) ])
 >- (simp [callWalkM] >> rpt strip_tac >> pairarg_tac >> fs [] >>
     ‘rangeM site names n (y,k,ds)’ by metis_tac [] >> fs [rangeM_def])
 >- (strip_tac >> simp [operatorM] >> rpt gen_tac >> pairarg_tac >> fs [] >>
     ‘rangeM site names n (y,k,ds)’ by metis_tac [] >> fs [rangeM_def])
 >- simp [wNil,rangeM_def]
 >> simp [wCons] >> rpt strip_tac >> rpt (pairarg_tac >> fs []) >>
 ‘rangeM site names n (x,j,ds) ∧ rangeM site names j (y,k,es)’ by metis_tac [] >>
 drule_all appendM >> simp [rangeM_def] >> strip_tac >> simp []
QED
Theorem defsRangeM:
 distinctM site ⇒ ∀ds n. EVERY scopedM ds ⇒ rangeM site names n (defsM site names sh fr ds n)
Proof
 strip_tac >> Induct >> simp [defsM_def,rangeM_def] >> gen_tac >> PairCases_on ‘h’ >>
 simp [defsM_def,scopedM_def] >> rpt strip_tac >> rpt (pairarg_tac >> fs []) >>
 ‘rangeM site names n (y,j,ds')’ by metis_tac [walkRangeM] >>
 ‘rangeM site names j (ys,k,es)’ by metis_tac [] >> drule_all appendM >> simp [rangeM_def] >> strip_tac >> simp []
QED
Theorem allocationM:
 distinctM site ∧ ALL_DISTINCT (MAP FST ds) ∧ EVERY scopedM ds ⇒
 EVERY (rowM sh fr) (programM site sh fr ds) ∧ ALL_DISTINCT (MAP FST (programM site sh fr ds))
Proof
 strip_tac >> simp [checkedProgramM,programM_def] >> pairarg_tac >>
 drule_all defsCheckedM >> strip_tac >>
 ‘rangeM site (MAP FST ds) 0 (ys,k,lifts)’ by metis_tac [defsRangeM] >>
 fs [rangeM_def,ALL_DISTINCT_APPEND] >> metis_tac []
QED
val _=export_theory();
