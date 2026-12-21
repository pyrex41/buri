open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory;
open GuardedTheory Pure5Theory BackEdge4Theory AdminTheory DialogTheory HeapTheory RetimingTheory;
val _ = new_theory "Checked5";
(* Only named edges may cite N. Lambda bodies must have a finite
   structural derivation under their actual captured slots. *)
Inductive cert5:
[~computed:] pure5 l a v ∧ pure5 r b v ⇒ cert5 p q N l a r b
[~special:] ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 pure5 l e v ∧ pure5 r f rval ∧ LENGTH xs = LENGTH (argsK v) ∧ LENGTH ys = LENGTH (argsK rval) ∧
 N (ZIP (xs,argsK v)) a (ZIP (ys,argsK rval)) b ⇒
 cert5 p q N l (Named i e) r (Named j f)
[~chosen:] pure5 l g (if test then Sym 1 else Sym 0) ∧
 cert5 p q N l (if test then a else b) r d ⇒ cert5 p q N l (IfK g a b) r d
[~value:]
  leaf l a = SOME v ∧ leaf r b = SOME v ⇒ cert5 p q N l a r b
[~pair:]
  cert5 p q N l a r b ∧ cert5 p q N l c r d ⇒
  cert5 p q N l (More a c) r (More b d)
[~prim:]
  cert5 p q N l a r b ⇒ cert5 p q N l (Prim k a) r (Prim k b)
[~seq:]
  cert5 p q N l a r b ∧ cert5 p q N l c r d ⇒
  cert5 p q N l (SeqK a c) r (SeqK b d)
[~branch:]
  cert5 p q N l g r h ∧ cert5 p q N l a r b ∧ cert5 p q N l c r d ⇒
  cert5 p q N l (IfK g a c) r (IfK h b d)
[~localK:]
  cert5 p q N l a r b ∧ (∀v. cert5 p q N ((i,v)::l) c ((j,v)::r) d) ⇒
  cert5 p q N l (Local i a c) r (Local j b d)
[~lambda:]
  ((captures (SOME binder) a l = []) ⇔ (captures (SOME binder) b r = [])) ∧
  (∀x. cert5 p q N ((binder,x)::captures (SOME binder) a l) a
                   ((binder,x)::captures (SOME binder) b r) b) ⇒
  cert5 p q N l (Lam site (SOME binder) a) r (Lam site (SOME binder) b)
[~thunk:]
  ((captures NONE a l = []) ⇔ (captures NONE b r = [])) ∧
  cert5 p q N (captures NONE a l) a (captures NONE b r) b ⇒
  cert5 p q N l (Lam site NONE a) r (Lam site NONE b)
[~invoke:]
  cert5 p q N l a r b ∧ cert5 p q N l c r d ⇒
  cert5 p q N l (Invoke a c) r (Invoke b d)
[~call:]
  ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
  LENGTH xs = LENGTH ys ∧ cert5 p q N l args r rest ∧
  (∀vs. LENGTH vs = LENGTH xs ⇒ N (ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
  cert5 p q N l (Named i args) r (Named j rest)
[~fix:]
  ALOOKUP p i = SOME ([u],a) ∧ ALOOKUP q j = SOME ([],b) ∧
  leaf l x = SOME s ∧ N [(u,s)] a [] b ⇒
  cert5 p q N l (Named i (More x (Lit Nil))) r (Named j (Lit Nil))
[~yes:]
  leaf l g = SOME (Sym 1) ∧ cert5 p q N l a r d ⇒
  cert5 p q N l (IfK g a b) r d
[~no:]
  leaf l g = SOME (Sym 0) ∧ cert5 p q N l b r d ⇒
  cert5 p q N l (IfK g a b) r d
[~read:] cert5 p q N l a r b ⇒ cert5 p q N l a r (SeqK (Var z) b)
[~slot:] cert5 p q N l a ((z,Num 0)::r) b ⇒ cert5 p q N l a r (Local z (Lit (Num 0)) b)
[~trap:] cert5 p q N l a r b ∧ cert5 p q N l c r d ⇒ cert5 p q N l (Trap a c) r (Trap b d)
[~enter:] cert5 p q N l (Enter fnval av) r (Enter fnval av)
[~view:] cert5 p q N l a r b ⇒ cert5 p q N l (View a) r (View b)
[~edge:] cert5 p q N l (Named i a) r (Named j b) ⇒ cert5 p q N l (Edge i a) r (Edge j b)
[~delay:] cert5 p q N l a r b ⇒ cert5 p q N l (View a) r b
[~drop:] ALOOKUP p i = SOME (u::xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 leaf l x = SOME s ∧ LENGTH xs = LENGTH ys ∧ cert5 p q N l (View args) r rest ∧
 (∀vs. LENGTH vs = LENGTH xs ⇒ N ((u,s)::ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
 cert5 p q N l (Named i (More x args)) r (Named j rest)
[~miss:] ALOOKUP p i = NONE ∧ ALOOKUP q i = NONE ∧ cert5 p q N l a r b ⇒
 cert5 p q N l (Named i a) r (Named i b)
End

Definition closed5_def:
 closed5 p q N ⇔ ∀l a r b. N l a r b ⇒ cert5 p q N l a r b
End
Theorem cert5_step:
 closed5 p q N ∧ reentry (cert5 p q N) p q n ∧
 (∀l a r b. cert5 p q N l a r b ⇒ timed (cert5 p q N) p q n l a r b) ⇒
 ∀l a r b. cert5 p q N l a r b ⇒ timed (cert5 p q N) p q (SUC n) l a r b
Proof
 strip_tac >> ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’] cert5_strongind) >>
 rpt conj_tac >> rpt strip_tac >> fs [closed5_def]
 >- metis_tac [pure_timed]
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
Theorem guarded5:
 closed5 p q N ⇒
 ∀n. (∀l a r b. cert5 p q N l a r b ⇒ timed (cert5 p q N) p q n l a r b) ∧
     reentry (cert5 p q N) p q n
Proof
 strip_tac >> Induct >- simp [idle,reentry_def] >>
 metis_tac [timed_enter,cert5_step]
QED
Theorem clients5:
 closed5 p q N ∧ cert5 p q N l a r b ∧ worlds (cert5 p q N) w t ⇒
 ∀ks out. replay p (λk. evalK p k l a w) ks out ⇔ replay q (λk. evalK q k r b t) ks out
Proof
 strip_tac >> drule guarded5 >> strip_tac >>
 simp [replay_def] >> rpt gen_tac >>
 ho_match_mp_tac (GEN_ALL replay_step) >> qexists_tac ‘cert5 p q N’ >>
 metis_tac [timed_def,dialogue_sound]
QED
Theorem cert4_included:
 ∀l a r b. cert4 p q N l a r b ⇒ cert5 p q N l a r b
Proof
 ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’] cert4_ind) >>
 rpt conj_tac >> rpt strip_tac
 >- (irule cert5_value >> metis_tac [])
 >- (irule cert5_pair >> metis_tac [])
 >- (irule cert5_prim >> metis_tac [])
 >- (irule cert5_seq >> metis_tac [])
 >- (irule cert5_branch >> metis_tac [])
 >- (irule cert5_localK >> metis_tac [])
 >- (irule cert5_lambda >> metis_tac [])
 >- (irule cert5_thunk >> metis_tac [])
 >- (irule cert5_invoke >> metis_tac [])
 >- (irule cert5_call >> metis_tac [])
 >- (irule cert5_fix >> metis_tac [])
 >- (irule cert5_yes >> metis_tac [])
 >- (irule cert5_no >> metis_tac [])
 >- (irule cert5_read >> metis_tac [])
 >- (irule cert5_slot >> metis_tac [])
 >- (irule cert5_trap >> metis_tac [])
 >- (irule cert5_enter >> metis_tac [])
 >- (irule cert5_view >> metis_tac [])
 >- (irule cert5_edge >> metis_tac [])
 >- (irule cert5_delay >> metis_tac [])
 >- (irule cert5_drop >> metis_tac [])
 >> irule cert5_miss >> metis_tac []
QED
Theorem closed4_included:
 closed4 p q N ⇒ closed5 p q N
Proof simp [closed4_def,closed5_def] >> metis_tac [cert4_included]
QED
val _=export_theory();

