open Dispatch5Theory Selection5Theory ReconstructTheory AllocationKeysTheory;
open Vector6Theory;
open arithmeticTheory ActiveSearchTheory Call6Theory Pruning6Theory ActiveKeysTheory RawTheory;
open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory;
open GuardedTheory Pure5Theory BackEdge4Theory AdminTheory DialogTheory HeapTheory RetimingTheory;
open Checked6Theory ContractTheory ContractCallTheory;
open RepairFTheory SynthGTheory;
open RetainedGTheory ContextHTheory;
open ContextualJTheory BoundsKTheory;
val _=new_theory "ContextualK";
(* Retain the original judgments and add one guarded dispatch case. *)
Inductive certBound:
[~projection:] ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y. MEM (x,y) obs ⇒ certBound p q N l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferBoundK r rest) (enc (prune ps vs)) ⇒
 N (ZIP (xs,vs)) a (ZIP (prune ps xs,prune ps vs)) b) ⇒
 certBound p q N l (Named i args) r (Named j rest)
[~contextual:] ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y. MEM (x,y) obs ⇒ certBound p q N l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferEnvH r rest) (enc (prune ps vs)) ⇒
 N (ZIP (xs,vs)) a (ZIP (prune ps xs,prune ps vs)) b) ⇒
 certBound p q N l (Named i args) r (Named j rest)
[~retained:] ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y. MEM (x,y) obs ⇒ certBound p q N l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferG rest) (enc (prune ps vs)) ⇒
 N (ZIP (xs,vs)) a (ZIP (prune ps xs,prune ps vs)) b) ⇒
 certBound p q N l (Named i args) r (Named j rest)
[~mixed:] ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧ checkC ctx args pat pf ∧ contextC ctx l ∧
 (∀x y. MEM (x,y) obs ⇒ certBound p q N l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC pat (enc vs) ⇒ N (ZIP (xs,vs)) a (ZIP (prune ps xs,prune ps vs)) b) ⇒
 certBound p q N l (Named i args) r (Named j rest)
[~contract:]
 ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧ LENGTH xs = LENGTH ys ∧
 checkC ctx args pat pf ∧ contextC ctx l ∧ certBound p q N l args r rest ∧
 (∀v. satC pat v ∧ LENGTH xs = LENGTH (argsK v) ⇒
       N (ZIP (xs,argsK v)) a (ZIP (ys,argsK v)) b) ⇒
 certBound p q N l (Named i args) r (Named j rest)
[~computed:] pure5 l a v ∧ pure5 r b v ⇒ certBound p q N l a r b
[~pruned:] ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y. MEM (x,y) obs ⇒ certBound p q N l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ⇒ N (ZIP (xs,vs)) a (ZIP (prune ps xs,prune ps vs)) b) ⇒
 certBound p q N l (Named i args) r (Named j rest)
[~special:] ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 pure5 l e v ∧ pure5 r f rval ∧ LENGTH xs = LENGTH (argsK v) ∧ LENGTH ys = LENGTH (argsK rval) ∧
 N (ZIP (xs,argsK v)) a (ZIP (ys,argsK rval)) b ⇒
 certBound p q N l (Named i e) r (Named j f)
[~chosen:] pure5 l g (if test then Sym 1 else Sym 0) ∧
 certBound p q N l (if test then a else b) r d ⇒ certBound p q N l (IfK g a b) r d
[~value:]
  leaf l a = SOME v ∧ leaf r b = SOME v ⇒ certBound p q N l a r b
[~pair:]
  certBound p q N l a r b ∧ certBound p q N l c r d ⇒
  certBound p q N l (More a c) r (More b d)
[~prim:]
  certBound p q N l a r b ⇒ certBound p q N l (Prim k a) r (Prim k b)
[~seq:]
  certBound p q N l a r b ∧ certBound p q N l c r d ⇒
  certBound p q N l (SeqK a c) r (SeqK b d)
[~branch:]
  certBound p q N l g r h ∧ certBound p q N l a r b ∧ certBound p q N l c r d ⇒
  certBound p q N l (IfK g a c) r (IfK h b d)
[~localK:]
  certBound p q N l a r b ∧ (∀v. certBound p q N ((i,v)::l) c ((j,v)::r) d) ⇒
  certBound p q N l (Local i a c) r (Local j b d)
[~lambda:]
  ((captures (SOME boundVar6) a l = []) ⇔ (captures (SOME boundVar6) b r = [])) ∧
  (∀x. certBound p q N ((boundVar6,x)::captures (SOME boundVar6) a l) a
                   ((boundVar6,x)::captures (SOME boundVar6) b r) b) ⇒
  certBound p q N l (Lam site (SOME boundVar6) a) r (Lam site (SOME boundVar6) b)
[~thunk:]
  ((captures NONE a l = []) ⇔ (captures NONE b r = [])) ∧
  certBound p q N (captures NONE a l) a (captures NONE b r) b ⇒
  certBound p q N l (Lam site NONE a) r (Lam site NONE b)
[~invoke:]
  certBound p q N l a r b ∧ certBound p q N l c r d ⇒
  certBound p q N l (Invoke a c) r (Invoke b d)
[~call:]
  ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
  LENGTH xs = LENGTH ys ∧ certBound p q N l args r rest ∧
  (∀vs. LENGTH vs = LENGTH xs ⇒ N (ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
  certBound p q N l (Named i args) r (Named j rest)
[~fix:]
  ALOOKUP p i = SOME ([u],a) ∧ ALOOKUP q j = SOME ([],b) ∧
  leaf l x = SOME s ∧ N [(u,s)] a [] b ⇒
  certBound p q N l (Named i (More x (Lit Nil))) r (Named j (Lit Nil))
[~yes:]
  leaf l g = SOME (Sym 1) ∧ certBound p q N l a r d ⇒
  certBound p q N l (IfK g a b) r d
[~no:]
  leaf l g = SOME (Sym 0) ∧ certBound p q N l b r d ⇒
  certBound p q N l (IfK g a b) r d
[~read:] certBound p q N l a r b ⇒ certBound p q N l a r (SeqK (Var z) b)
[~slot:] certBound p q N l a ((z,Num 0)::r) b ⇒ certBound p q N l a r (Local z (Lit (Num 0)) b)
[~trap:] certBound p q N l a r b ∧ certBound p q N l c r d ⇒ certBound p q N l (Trap a c) r (Trap b d)
[~enter:] certBound p q N l (Enter fnval av) r (Enter fnval av)
[~view:] certBound p q N l a r b ⇒ certBound p q N l (View a) r (View b)
[~edge:] certBound p q N l (Named i a) r (Named j b) ⇒ certBound p q N l (Edge i a) r (Edge j b)
[~delay:] certBound p q N l a r b ⇒ certBound p q N l (View a) r b
[~drop:] ALOOKUP p i = SOME (u::xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 leaf l x = SOME s ∧ LENGTH xs = LENGTH ys ∧ certBound p q N l (View args) r rest ∧
 (∀vs. LENGTH vs = LENGTH xs ⇒ N ((u,s)::ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
 certBound p q N l (Named i (More x args)) r (Named j rest)
[~miss:] ALOOKUP p i = NONE ∧ ALOOKUP q i = NONE ∧ certBound p q N l a r b ⇒
 certBound p q N l (Named i a) r (Named i b)
End

Definition closedBound_def:
 closedBound p q N ⇔ ∀l a r b. N l a r b ⇒ certBound p q N l a r b
End
Theorem stepBound:
 closedBound p q N ∧ reentry (certBound p q N) p q n ∧
 (∀m. m ≤ n ⇒ ∀l a r b. certBound p q N l a r b ⇒ timed (certBound p q N) p q m l a r b) ⇒
 ∀l a r b. certBound p q N l a r b ⇒ timed (certBound p q N) p q (SUC n) l a r b
Proof
 strip_tac >>
 ‘∀l a r b. certBound p q N l a r b ⇒ timed (certBound p q N) p q n l a r b’ by metis_tac [LESS_EQ_REFL] >>
 ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’] certBound_strongind) >>
 rpt conj_tac >> rpt strip_tac >> fs [closedBound_def]
 >- (irule dispatchBoundK >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule dispatchEnvH >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule dispatchG >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule mixed_callF >> qexistsl_tac [‘a’,‘b’,‘ctx’,‘obs’,‘pat’,‘pf’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule callC >> reverse conj_tac >- metis_tac [] >> qexistsl_tac [‘a’,‘b’,‘ctx’,‘pat’,‘pf’,‘xs’,‘ys’] >>
     simp [] >> metis_tac [])
 >- metis_tac [pure_timed]
 >- (irule prune_call6 >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule specialized_call >> metis_tac [])
 >- metis_tac [pure_select]
 >- (rw [timed_def] >> irule tracks_step >> BETA_TAC >>
     imp_res_tac leaf_eval >> simp [] >> irule tracks_const >> simp [agrees_def])
 >- metis_tac [timed_pair]
 >- metis_tac [timed_prim]
 >- metis_tac [timed_seq]
 >- metis_tac [timed_branch]
 >- metis_tac [timed_local]
 >- (rw [timed_def] >> irule tracks_step >> simp [evalK_def] >>
     irule tracks_const >> irule allocate_sim >> simp [allocOK_def,opens_def])
 >- (rw [timed_def] >> irule tracks_step >> simp [evalK_def] >>
     irule tracks_const >> irule allocate_sim >> simp [allocOK_def,opens_def])
 >- metis_tac [timed_invoke]
 >- (irule timed_call >> metis_tac [])
 >- (irule timed_fixed >> metis_tac [])
 >- (irule (SIMP_RULE std_ss [] (Q.INST [‘test’|->‘T’] timed_select)) >> metis_tac [])
 >- (irule (SIMP_RULE std_ss [] (Q.INST [‘test’|->‘F’] timed_select)) >> metis_tac [])
 >- metis_tac [marker_read]
 >- metis_tac [marker_let]
 >- metis_tac [timed_trap]
 >- metis_tac [timed_enter,reentry_def]
 >- (rw [timed_def] >> irule tracks_step >> simp [evalK_def] >> metis_tac [timed_def])
 >- (rw [timed_def] >> irule tracks_step >> simp [evalK_def] >> metis_tac [timed_def])
 >- metis_tac [delay_view]
 >- (irule timed_drop >> metis_tac [])
 >> rw [timed_def] >> irule tracks_step >> simp [evalK_def] >>
 ho_match_mp_tac (GEN_ALL tracks_bind) >> BETA_TAC >> conj_tac >- metis_tac [timed_def] >>
 rpt strip_tac >> irule tracks_const >> simp [agrees_def,bad_def]
QED
Theorem guardedBound:
 closedBound p q N ⇒
 ∀n. (∀l a r b. certBound p q N l a r b ⇒ timed (certBound p q N) p q n l a r b) ∧
     reentry (certBound p q N) p q n
Proof
 strip_tac >> completeInduct_on ‘n’ >> Cases_on ‘n’ >> fs [GSYM LESS_EQ_IFF_LESS_SUC] >- simp [idle,reentry_def] >>
 metis_tac [LESS_EQ_REFL,timed_enter,stepBound]
QED
Theorem clientsBound:
 closedBound p q N ∧ certBound p q N l a r b ∧ worlds (certBound p q N) w t ⇒
 ∀ks out. replay p (λk. evalK p k l a w) ks out ⇔ replay q (λk. evalK q k r b t) ks out
Proof
 strip_tac >> drule guardedBound >> strip_tac >>
 simp [replay_def] >> rpt gen_tac >>
 ho_match_mp_tac (GEN_ALL replay_step) >> qexists_tac ‘certBound p q N’ >>
 metis_tac [timed_def,dialogue_sound]
QED

Theorem embedEnv_Bound:
 ∀l a r b. certEnv p q N l a r b ⇒ certBound p q N l a r b
Proof
 ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’] certEnv_ind) >> rpt conj_tac >| [
 metis_tac [certBound_contextual],
 metis_tac [certBound_retained],
 metis_tac [certBound_mixed],
 metis_tac [certBound_contract],
 metis_tac [certBound_computed],
 metis_tac [certBound_pruned],
 metis_tac [certBound_special],
 metis_tac [certBound_chosen],
 metis_tac [certBound_value],
 metis_tac [certBound_pair],
 metis_tac [certBound_prim],
 metis_tac [certBound_seq],
 metis_tac [certBound_branch],
 metis_tac [certBound_localK],
 metis_tac [certBound_lambda],
 metis_tac [certBound_thunk],
 metis_tac [certBound_invoke],
 metis_tac [certBound_call],
 metis_tac [certBound_fix],
 metis_tac [certBound_yes],
 metis_tac [certBound_no],
 metis_tac [certBound_read],
 metis_tac [certBound_slot],
 metis_tac [certBound_trap],
 metis_tac [certBound_enter],
 metis_tac [certBound_view],
 metis_tac [certBound_edge],
 metis_tac [certBound_delay],
 metis_tac [certBound_drop],
 metis_tac [certBound_miss]]
QED
Theorem closed_embeddingBound:
 closedEnv p q N ⇒ closedBound p q N
Proof metis_tac [closedEnv_def,closedBound_def,embedEnv_Bound]
QED
val _=export_theory();
