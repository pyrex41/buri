open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open RawTheory GenerateTheory AllocationKeysTheory RegistryDTheory OriginDTheory Link6Theory
 SourceDTheory LexicalTheory GatherITheory InvertTheory;
val _=new_theory "SiteI";
(* Scope and arity are ordinary source constraints. The stronger inversion
   theorem below does not need these checks or even a main function. *)
Inductive scopedI:
[~variable:] MEM i vs ⇒ scopedI ds vs (Sym i)
[~literal:] scopedI ds vs (enc [Sym 8;v])
[~closure:] scopedI ds (i::vs) a ⇒ scopedI ds vs (enc [Sym 167;p;Sym i;a])
[~branch:] scopedI ds vs a ∧ scopedI ds vs b ∧ scopedI ds vs c ⇒
 scopedI ds vs (enc [Sym 15;a;b;c])
[~unary:] MEM i [19;20;23;37;43;58] ∧ scopedI ds vs a ⇒ scopedI ds vs (enc [Sym i;a])
[~binary:] MEM i [7;16;17;29;62;63;126;134] ∧ scopedI ds vs a ∧ scopedI ds vs b ⇒
 scopedI ds vs (enc [Sym i;a;b])
[~call:] ALOOKUP ds i = SOME (enc (MAP Sym formalVarsI),a:datum) ∧ LENGTH xs = LENGTH formalVarsI ∧
 (∀u. MEM u xs ⇒ scopedI ds vs u) ⇒ scopedI ds vs (Cell (Sym 5) (Cell (Sym i) (enc xs)))
End
Definition specWF_def:
 specWF p ⇔ ∃ds. p = tableI ds ∧ wfTableI ds ∧ ALL_DISTINCT (MAP FST ds) ∧
 (∃i j a. ALOOKUP ds 2 = SOME (enc [Sym i;Sym j],a)) ∧
 ∀f ns a. MEM (f,ns,a) ds ⇒ ∃vs. ns = enc (MAP Sym vs) ∧ ALL_DISTINCT vs ∧ scopedI ds vs a
End
Definition specOnline_def:
 specOnline p s r d ⇔ acalls [F;F;F;F;F] [p;s] (enc [rootKey s;r;d])
End
Definition registryI_def:
 registryI (siteRows:(datum # datum # datum # datum) list) =
 FLAT (MAP (λ(k,vs,y,c). sites6 y) siteRows)
End
Definition liveI_def:
 liveI (siteRows:(datum # datum # datum # datum) list) k path ⇔ ∃vs y c. MEM (k,vs,y,c) siteRows ∧ MEM path (liveD NodeD y)
End
Definition specTotalOrigins_def:
 specTotalOrigins p r d ⇔ ∃ds siteRows. p = tableI ds ∧ r = bodiesI siteRows ∧ d = proofsI siteRows ∧
 ∀k path. liveI siteRows k path ⇒
  (∃i ns a. frontI k = Sym i ∧ ALOOKUP ds i = SOME (ns,a) ∧
   MEM path (sourceD BodyD (enc [Sym i]) a)) ∧
  INDEX_OF path (registryI siteRows) = SOME (idsD (registryI siteRows) path) ∧
  idsD (registryI siteRows) path < LENGTH (registryI siteRows)
End
Definition specInjectiveAcrossKeys_def:
 specInjectiveAcrossKeys (p:datum) r d ⇔ ∃siteRows. r = bodiesI siteRows ∧ d = proofsI siteRows ∧
 ∀k j path other a b w t. liveI siteRows k path ∧ liveI siteRows j other ⇒
   (FST (allocate (idsD (registryI siteRows)) (Shared path) a w) =
    FST (allocate (idsD (registryI siteRows)) (Shared other) b t) ⇔ path = other)
End
Theorem registeredI:
 liveI siteRows k path ⇒
 INDEX_OF path (registryI siteRows) = SOME (idsD (registryI siteRows) path) ∧
 idsD (registryI siteRows) path < LENGTH (registryI siteRows)
Proof
 strip_tac >> irule registeredD >> fs [liveI_def,registryI_def,MEM_FLAT,MEM_MAP] >>
 qexists_tac ‘sites6 y’ >> simp [] >> reverse conj_tac >- metis_tac [live_subset] >>
 qexists_tac ‘(k,vs,y,c)’ >> simp []
QED
Theorem originI:
 EVERY (λ(k,vs,y,c). belongsI ds k y) siteRows ∧ liveI siteRows k path ⇒
 ∃i ns a. frontI k = Sym i ∧ ALOOKUP ds i = SOME (ns,a) ∧ MEM path (sourceD BodyD (enc [Sym i]) a)
Proof
 simp [EVERY_MEM,liveI_def] >> strip_tac >>
 first_x_assum (qspec_then ‘(k,vs,y,c)’ mp_tac) >>
 simp [belongsI_def,checkedD_def,EVERY_MEM] >> metis_tac []
QED
Theorem graphI:
 linkedI ds r d ⇒ specTotalOrigins (tableI ds) r d ∧ specInjectiveAcrossKeys (tableI ds) r d
Proof
 rw [linkedI_def,specTotalOrigins_def,specInjectiveAcrossKeys_def]
 >- (qexistsl_tac [‘ds’,‘rs'’] >> simp [] >> metis_tac [originI,registeredI])
 >> qexists_tac ‘rs'’ >> simp [] >> metis_tac [shared_stable,shared_separate,uniqueD]
QED
Theorem successful_onlineI:
 wfTableI ds ∧ specOnline (tableI ds) s r d ⇒ linkedI ds r d
Proof
 rw [specOnline_def,acalls_def,yields_def] >>
 first_x_assum (qspec_then ‘b’ mp_tac) >> simp [] >> metis_tac [mainI]
QED
Theorem general_sitesI:
 ∀ds s r d. wfTableI ds ∧ specOnline (tableI ds) s r d ⇒
 specTotalOrigins (tableI ds) r d ∧ specInjectiveAcrossKeys (tableI ds) r d
Proof metis_tac [successful_onlineI,graphI]
QED
Theorem site_mapping_complete:
 ∀p s r d. specWF p ∧ specOnline p s r d ⇒ specTotalOrigins p r d ∧ specInjectiveAcrossKeys p r d
Proof rw [specWF_def] >> metis_tac [general_sitesI]
QED
val _=export_theory();




