open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open AgendaTheory Work5Theory Sites5Theory Link6Theory IssuedTheory LocalShapeTheory pred_setTheory;

val _=new_theory "RowsShape";
val dr=“[F;F;T;T;T;T]”;
val sl=“[F;F;F;T;T;F]”;
Theorem scan_last:
 scan F x ks ⇒ scan T (Cell x Nil) ks
Proof metis_tac [scan_cons,scan_nil,APPEND]
QED
Theorem scan_front:
 scan F x [] ∧ scan T xs ks ⇒ scan T (Cell x xs) ks
Proof metis_tac [scan_cons,APPEND_NIL]
QED
Theorem nested_sites:
 set (sites6 x) ⊆ set (sites6 (Cell a (Cell x Nil))) ∧
 set (sites6 x) ⊆ set (sites6 (Cell a (Cell b (Cell c (Cell x Nil)))))
Proof simp [sites6_def,SUBSET_DEF] >> metis_tac []
QED
Inductive surfaceS:
[~literal:] surfaceS z (DoneS litvalue) (quoteD litvalue) (Sym 166)
[~send:] surfaceS (Cell (Num 0) z) u y c ⇒
 surfaceS z (SendS u) (enc [Sym 43;y]) (enc [Sym 176;c])
[~bind:] surfaceS (Cell (Num 0) z) u y c ⇒
 surfaceS z (BindS p v u) (enc [Sym 167;quoteD (enc [Sym p;z]);Sym v;y]) (enc [Sym 175;z;Sym p;c])
[~jump:] surfaceS z (JumpS i) (enc [Sym 39;keyS i;Nil;why]) (enc [Sym 121])
End
Theorem drivesS:
 ∀u ns ps h z.
 (∀i. MEM i (jumpsS u) ⇒ EVERY (ActiveKeys$ancestor (Sym i) ([]:datum list)) h) ⇒
 ∃y c. acalls ^dr [coreS u;ns;ps;enc h;z] (Cell y c) ∧
       scan F y (MAP keyS (jumpsS u)) ∧ surfaceS z u y c ∧ set (pathsS z u) ⊆ set (sites6 y)
Proof
 Induct >> simp [jumpsS_def,pathsS_def] >> rpt strip_tac
 >- (qexistsl_tac [‘quoteD d’,‘Sym 166’] >> simp [surfaceS_literal] >> simp [run_done,quoteD_def,scan_quote,coreS_def] >>
     metis_tac [run_done,coreS_def,quoteD_def])
 >- (first_x_assum (qspecl_then [‘ns’,‘ps’,‘h’,‘Cell (Num 0) z’] mp_tac) >>
     simp [] >> strip_tac >> qexistsl_tac [‘enc [Sym 43;y]’,‘enc [Sym 176;c]’] >>
     rpt conj_tac >- metis_tac [run_send]
     >- (simp [enc_def] >> irule scan_compound >> simp [scan_last]) >- metis_tac [surfaceS_send] >>
     simp [enc_def] >> metis_tac [nested_sites,SUBSET_TRANS])
 >- (first_x_assum (qspecl_then [‘Cell (Sym n) ns’,‘Cell (Sym 9) ps’,‘h’,‘Cell (Num 0) z’] mp_tac) >>
     simp [] >> strip_tac >>
     qexistsl_tac [‘enc [Sym 167;quoteD (enc [Sym n0;z]);Sym n;y]’,‘enc [Sym 175;z;Sym n0;c]’] >>
     rpt conj_tac >- metis_tac [run_bind]
     >- (simp [enc_def,quoteD_def] >> irule scan_compound >> simp [] >>
         irule scan_front >> simp [scan_quote] >> irule scan_front >> simp [scan_atom,scan_last]) >>
     TRY (irule surfaceS_bind >> simp [] >> NO_TAC) >> TRY (irule emitted6 >> NO_TAC) >> simp [enc_def] >> metis_tac [nested_sites,SUBSET_TRANS])
 >> drule run_jump >> disch_then (qspecl_then [‘z’,‘ps’,‘ns’] strip_assume_tac) >>
 qexistsl_tac [‘enc [Sym 39;keyS n;Nil;why]’,‘enc [Sym 121]’] >> simp [surfaceS_jump] >>
 simp [enc_def] >> metis_tac [scan_edge,scan_nil]
QED

Definition formalsS_def:
 formalsS (i:num) = if i = 2 then [Sym 113;Sym 36] else []
End
Definition patternsS_def:
 patternsS s (i:num) = if i = 2 then [quoteD s;Sym 9] else []
End
Definition labelS_def:
 labelS s i = enc [Sym i;enc (patternsS s i)]
End
Definition programS_def:
 programS p = MAP (λ(i,u). rowD (Sym i) (enc (formalsS i)) (coreS u)) p
End
Definition outputS_def:
 outputS i = enc (if (i:num) = 2 then [Sym 36] else [])
End
Theorem paramsS:
 acalls [F;F;F;T;T;T] [enc (formalsS i);enc (patternsS s i)] (outputS i)
Proof
 ‘outputS i = enc (prune (patternsS s i) (formalsS i))’ by
  (rw [outputS_def,formalsS_def,patternsS_def,prune_def,staticD_def,quoteD_def]) >>
 pop_assum (fn th => PURE_REWRITE_TAC [th]) >> irule AllocationKeysTheory.params_ok >>
 Cases_on ‘i = 2’ >> simp [patternsS_def,formalsS_def]
 >> metis_tac [holds_literal,holds_any]
QED
Theorem unfoldS:
 enc (programS ((i,u)::p)) =
 Cell (rowD (Sym i) (enc (formalsS i)) (coreS u)) (enc (programS p))
Proof simp [programS_def,enc_def]
QED
Theorem selectS:
 ∀p. ALOOKUP p i = SOME u ∧
 acalls ^dr [coreS u;enc (formalsS i);enc (patternsS s i);h;enc [Sym i]] (Cell y c) ⇒
 acalls ^sl [enc (programS p);labelS s i;h] (item (labelS s i) (outputS i) y c)
Proof
 Induct >> simp [] >> qx_gen_tac ‘entryS’ >> PairCases_on ‘entryS’ >>
 Cases_on ‘entryS0 = i’ >> gvs [ALOOKUP_def] >> rpt strip_tac >>
 PURE_REWRITE_TAC [unfoldS,labelS_def]
 >- (irule select_firstS >> simp [paramsS]) >>
 irule select_nextS >> fs [labelS_def]
QED
val _=export_theory();

