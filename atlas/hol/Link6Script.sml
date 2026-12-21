open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open pred_setTheory Sites5Theory Work5Theory IssuedTheory AgendaTheory AllocationDataTheory;
val _=new_theory "Link6";
Definition top6_def:
 (top6 (Cell (Sym 167) (Cell (Cell (Sym 8) (Cell (Cell pol (Cell path Nil)) Nil)) rest)) = [path]) ∧
 (top6 x = [])
End
Definition sites6_def:
 (sites6 (Cell a b) = top6 (Cell a b) ++ sites6 a ++ sites6 b) ∧
 (sites6 x = [])
End
Definition registry6_def:
 registry6 g out = FLAT (MAP (λ(k,h). sites6 (g k h)) out)
End
Theorem emitted6:
 MEM path (sites6 (enc [Sym 167;quoteD (enc [pol;path]);Sym v;body]))
Proof simp [enc_def,quoteD_def,Once sites6_def,top6_def]
QED
Theorem member6:
 MEM (k,h) out ∧ MEM path (sites6 (g k h)) ⇒ MEM path (registry6 g out)
Proof
 simp [registry6_def,MEM_FLAT,MEM_MAP] >> rpt strip_tac >>
 qexists_tac ‘sites6 (g k h)’ >> simp [] >> qexists_tac ‘(k,h)’ >> simp []
QED
Theorem site_graph6:
 MEM (k,h) out ∧ MEM path (sites6 (g k h)) ∧
 MEM (j,t) out ∧ MEM other (sites6 (g j t)) ⇒
 (site5 (registry6 g out) path = site5 (registry6 g out) other ⇔ path = other)
Proof metis_tac [site_unique,member6]
QED
Theorem resolve6:
 ∀out. MEM key (MAP FST out) ⇒ ∃h. ALOOKUP out key = SOME h
Proof
 Induct >> simp [] >> gen_tac >> PairCases_on ‘h’ >> rw [ALOOKUP_def] >> metis_tac []
QED
Theorem linked6:
 local5 p next a f g d ∧ (rootKey s,[]) ∈ a ∧ frontier_keys p next sigs ⇒
 ∃out. (∀z. acalls [F;F;F;F;F] [enc p;s] z ⇔
           z = enc [rootKey s;recordsD f g out;certs5 d out]) ∧
 set out ⊆ a ∧ ALL_DISTINCT (MAP FST out) ∧
 (∃h. ALOOKUP out (rootKey s) = SOME h) ∧
 (∀k h j. MEM (k,h) out ∧ MEM j (next k h) ⇒ ∃t. ALOOKUP out j = SOME t) ∧
 (∀k h path. MEM (k,h) out ∧ MEM path (sites6 (g k h)) ⇒
   INDEX_OF path (registry6 g out) = SOME (site5 (registry6 g out) path))
Proof
 strip_tac >> drule_all Work5Theory.online_bundle >> strip_tac >>
 qexists_tac ‘out’ >> fs [SUBSET_DEF] >> metis_tac [resolve6,member6,site_lookup]
QED
Definition dispatches6_def:
 dispatches6 p next sigs ⇔
 ∀k h key. LENGTH p ≤ LENGTH h ∧ MEM key (next k h) ⇒
 ∃fnm terms actuals why. MEM (fnm,LENGTH terms) sigs ∧
   acalls [T;F;F;F;T;T] [fnm;enc terms;Nil] (enc [Sym 39;key;actuals;why])
End
Theorem frontier6:
 dispatches6 p next sigs ⇒ frontier_keys p next sigs
Proof
 rw [dispatches6_def,frontier_keys_def] >> res_tac >>
 ‘enc [Sym 39;x;actuals;why] = enc [Sym 39;Raw$canonical fnm (LENGTH terms);enc terms;Sym 82]’
 by metis_tac [Work5Theory.w_unique_call,v5_frontier] >>
 fs [enc_def,MEM_MAP] >> qexists_tac ‘(fnm,LENGTH terms)’ >> simp []
QED
Theorem online_link6:
 local5 p next a f g d ∧ (rootKey s,[]) ∈ a ∧ dispatches6 p next sigs ⇒
 ∃out. (∀z. acalls [F;F;F;F;F] [enc p;s] z ⇔
           z = enc [rootKey s;recordsD f g out;certs5 d out]) ∧
 set out ⊆ a ∧ ALL_DISTINCT (MAP FST out) ∧
 (∃h. ALOOKUP out (rootKey s) = SOME h) ∧
 (∀k h j. MEM (k,h) out ∧ MEM j (next k h) ⇒ ∃t. ALOOKUP out j = SOME t) ∧
 (∀k h path. MEM (k,h) out ∧ MEM path (sites6 (g k h)) ⇒
   INDEX_OF path (registry6 g out) = SOME (site5 (registry6 g out) path))
Proof strip_tac >> irule linked6 >> metis_tac [frontier6]
QED
val _=export_theory();
