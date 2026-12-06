(* Shen/JIT Phase 2, round 3b: FunRel locality (decision note 10 Nov, as quoted in
   JitFrontD: a definition validates when its own callees do).

   JitLowerStep.FunRel is a whole-store, whole-machine relation: its four clauses
   quantify over every name in gfuns s and over every primitive name. That shape
   forces a per-definition validation to re-establish facts about definitions it
   never calls. This file states the same four clauses restricted to a named set
   of callees (FunRelOn) and proves:

   - restriction: a global FunRel gives FunRelOn for every callee set, and
     FunRelOn only shrinks when the set shrinks (FunRelOn_of_FunRel, FunRelOn_mono);
   - assembly: FunRelOn for a set follows from the singleton check at each of its
     members, and a global FunRel follows from the singleton check at every name
     (FunRelOn_of_singletons, FunRel_of_singletons);
   - irrelevance of the rest of the store / machine: FunRelOn ns depends, on the
     store side, only on lookup of names in ns in gfuns, and, on the machine side,
     only on m_gfun and m_heap (FunRelOn_store_ext, FunRelOn_machine_ext);
   - one-definition extension: a store that already validates a callee set ns
     still validates f :: ns after f's binding is installed, from f's own code
     witness alone, provided the callees' bindings are unchanged and f is not a
     primitive name (FunRelOn_add_user, FunRelOn_add_prim).

   Nothing here weakens FunRel or Com: FunRel and FunRelOn over a set containing
   every name coincide in the assembly direction above, and no theorem in
   JitLowerStep is restated. No axioms, no Admitted.
   DRAFT (paint, round 3b): not yet compiled in this worktree; see
   docs/paint/locality.md for the status. Do not cite as proved until
   scripts/prove is green on it. *)
From Stdlib Require Import List ZArith NArith PArith Bool String Lia.
From Buri Require Import Observation KLSyntax KLValue KLSemantics KLPort JitFloat JitBytecode JitMeta JitProfile JitLowerRel JitLowerKont JitLowerStable JitLowerPrim JitLowerStep.
Import ListNotations.
Module JitFunRelLocality.
Import Observation.Observation KLSyntax.KLSyntax KLValue.KLValue KLSemantics.KLSemantics KLPort.KLPort
 JitProfile.JitProfile JitLowerRel.JitLowerRel JitLowerStep.JitLowerStep.
Module B := JitBytecode.JitBytecode.

(* The four FunRel clauses, restricted to names in ns. The user clause is
   exactly fr_user at names in ns; likewise fr_none, fr_prim and fr_name. *)
Definition FunRelOn (ns : list name) (s : store) (m : B.machine) : Prop :=
 (forall f ps b, In f ns -> lookup f (gfuns s) = Some (FUser ps b) -> exists l c caps,
   B.tget (B.sym_of_text f) (B.m_gfun m) = Some (B.VClo l) /\
   B.tget l (B.m_heap m) = Some (B.OClo c caps) /\
   B.code_arity c = N.of_nat (List.length ps) /\ B.code_entry c = None /\ CompFn c ps b) /\
 (forall f, In f ns -> lookup f (gfuns s) = None -> forall l,
   B.tget (B.sym_of_text f) (B.m_gfun m) <> Some (B.VClo l)) /\
 (forall f p, In f ns -> lookup f (gfuns s) = Some (FPrim p) -> prim_of_name f = Some p) /\
 (forall f p, In f ns -> prim_of_name f = Some p -> lookup f (gfuns s) = Some (FPrim p)).

(* The singleton check at one name: what validating one definition means here. *)
Definition FunEntry (f : name) (s : store) (m : B.machine) : Prop := FunRelOn [f] s m.

(* ---------- restriction and assembly ---------- *)

Lemma FunRelOn_mono : forall ns ns' s m,
 (forall f, In f ns' -> In f ns) -> FunRelOn ns s m -> FunRelOn ns' s m.
Proof.
 intros ns ns' s m Hs (Hu & Hn & Hp & Hnm). repeat split.
 - intros f ps b Hf Hl. eapply Hu; [apply Hs; exact Hf | exact Hl].
 - intros f Hf Hl l. eapply Hn; [apply Hs; exact Hf | exact Hl].
 - intros f p Hf Hl. eapply Hp; [apply Hs; exact Hf | exact Hl].
 - intros f p Hf Hl. eapply Hnm; [apply Hs; exact Hf | exact Hl].
Qed.

Lemma FunRelOn_of_FunRel : forall ns s m, FunRel s m -> FunRelOn ns s m.
Proof.
 intros ns s m Fr. destruct Fr as [Hu Hn Hp Hnm]. repeat split.
 - intros f ps b _ Hl. eapply Hu; exact Hl.
 - intros f _ Hl l. eapply Hn; exact Hl.
 - intros f p _ Hl. eapply Hp; exact Hl.
 - intros f p _ Hl. eapply Hnm; exact Hl.
Qed.

Lemma FunRelOn_of_singletons : forall ns s m,
 (forall f, In f ns -> FunEntry f s m) -> FunRelOn ns s m.
Proof.
 intros ns s m Hs. repeat split.
 - intros f ps b Hf Hl. destruct (Hs f Hf) as (Hu & _ & _ & _). eapply Hu; [left; reflexivity | exact Hl].
 - intros f Hf Hl l. destruct (Hs f Hf) as (_ & Hn & _ & _). eapply Hn; [left; reflexivity | exact Hl].
 - intros f p Hf Hl. destruct (Hs f Hf) as (_ & _ & Hp & _). eapply Hp; [left; reflexivity | exact Hl].
 - intros f p Hf Hl. destruct (Hs f Hf) as (_ & _ & _ & Hnm). eapply Hnm; [left; reflexivity | exact Hl].
Qed.

Lemma FunRelOn_cons : forall f ns s m,
 FunEntry f s m -> FunRelOn ns s m -> FunRelOn (f :: ns) s m.
Proof.
 intros f ns s m Hf Hns. apply FunRelOn_of_singletons. intros g Hg. destruct Hg as [-> | Hg].
 - exact Hf.
 - eapply FunRelOn_mono; [| exact Hns]. intros x Hx. destruct Hx as [-> | []]. exact Hg.
Qed.

Lemma FunRel_of_singletons : forall s m,
 (forall f, FunEntry f s m) -> FunRel s m.
Proof.
 intros s m Hs. constructor.
 - intros f ps b Hl. destruct (Hs f) as (Hu & _ & _ & _). eapply Hu; [left; reflexivity | exact Hl].
 - intros f Hl l. destruct (Hs f) as (_ & Hn & _ & _). eapply Hn; [left; reflexivity | exact Hl].
 - intros f p Hl. destruct (Hs f) as (_ & _ & Hp & _). eapply Hp; [left; reflexivity | exact Hl].
 - intros f p Hl. destruct (Hs f) as (_ & _ & _ & Hnm). eapply Hnm; [left; reflexivity | exact Hl].
Qed.

(* A global FunRel is therefore exactly the per-name checks, with no coupling
   between distinct names. *)
Lemma FunRel_singletons_iff : forall s m,
 FunRel s m <-> (forall f, FunEntry f s m).
Proof.
 intros s m. split.
 - intros Fr f. eapply FunRelOn_of_FunRel; exact Fr.
 - apply FunRel_of_singletons.
Qed.

(* ---------- irrelevance of everything outside the callee set ---------- *)

Lemma FunRelOn_store_ext : forall ns s s' m,
 (forall f, In f ns -> lookup f (gfuns s') = lookup f (gfuns s)) ->
 FunRelOn ns s m -> FunRelOn ns s' m.
Proof.
 intros ns s s' m He (Hu & Hn & Hp & Hnm). repeat split.
 - intros f ps b Hf Hl. eapply Hu; [exact Hf |]. rewrite <- (He f Hf). exact Hl.
 - intros f Hf Hl l. eapply Hn; [exact Hf | rewrite <- (He f Hf); exact Hl].
 - intros f p Hf Hl. eapply Hp; [exact Hf |]. rewrite <- (He f Hf). exact Hl.
 - intros f p Hf Hl. rewrite (He f Hf). eapply Hnm; [exact Hf | exact Hl].
Qed.

Lemma FunRelOn_machine_ext : forall ns s m m',
 B.m_gfun m' = B.m_gfun m -> B.m_heap m' = B.m_heap m ->
 FunRelOn ns s m -> FunRelOn ns s m'.
Proof.
 intros ns s m m' Hg Hh (Hu & Hn & Hp & Hnm). repeat split.
 - intros f ps b Hf Hl. destruct (Hu f ps b Hf Hl) as (l & c & caps & Tg & Th & Ar & En & Cf).
   exists l, c, caps. rewrite Hg, Hh. repeat split; assumption.
 - intros f Hf Hl l. rewrite Hg. eapply Hn; eassumption.
 - intros f p Hf Hl. eapply Hp; eassumption.
 - intros f p Hf Hl. eapply Hnm; eassumption.
Qed.

(* Com, restricted the same way: no handlers, and the callee set validates. *)
Definition ComOn (ns : list name) (s : store) (m : B.machine) : Prop :=
 B.m_handlers m = [] /\ FunRelOn ns s m.

Lemma ComOn_of_Com : forall ns s m, Com s m -> ComOn ns s m.
Proof.
 intros ns s m (Hh & Fr). split; [exact Hh |]. eapply FunRelOn_of_FunRel; exact Fr.
Qed.

Lemma Com_of_ComOn_singletons : forall s m,
 B.m_handlers m = [] -> (forall f, FunEntry f s m) -> Com s m.
Proof.
 intros s m Hh Hs. split; [exact Hh |]. apply FunRel_of_singletons. exact Hs.
Qed.

(* ---------- the check at a single definition ---------- *)

(* A user definition validates on its own from its own code witness. It must
   not shadow a primitive name: fr_name would otherwise demand an FPrim entry
   where the store holds an FUser one, so no FunRel at all could contain it. *)
Lemma FunEntry_user : forall f ps b s m,
 prim_of_name f = None ->
 lookup f (gfuns s) = Some (FUser ps b) ->
 (exists l c caps,
   B.tget (B.sym_of_text f) (B.m_gfun m) = Some (B.VClo l) /\
   B.tget l (B.m_heap m) = Some (B.OClo c caps) /\
   B.code_arity c = N.of_nat (List.length ps) /\ B.code_entry c = None /\ CompFn c ps b) ->
 FunEntry f s m.
Proof.
 intros f ps b s m Hprim Hl Hw. unfold FunEntry. repeat split.
 - intros g ps' b' Hg Hgl. destruct Hg as [-> | []].
   rewrite Hl in Hgl. inversion Hgl; subst. exact Hw.
 - intros g Hg Hgl l. destruct Hg as [-> | []]. rewrite Hl in Hgl. discriminate Hgl.
 - intros g p Hg Hgl. destruct Hg as [-> | []]. rewrite Hl in Hgl. discriminate Hgl.
 - intros g p Hg Hgl. destruct Hg as [-> | []]. rewrite Hprim in Hgl. discriminate Hgl.
Qed.

Lemma FunEntry_prim : forall f p s m,
 lookup f (gfuns s) = Some (FPrim p) ->
 prim_of_name f = Some p ->
 FunEntry f s m.
Proof.
 intros f p s m Hl Hprim. unfold FunEntry. repeat split.
 - intros g ps b Hg Hgl. destruct Hg as [-> | []]. rewrite Hl in Hgl. discriminate Hgl.
 - intros g Hg Hgl l. destruct Hg as [-> | []]. rewrite Hl in Hgl. discriminate Hgl.
 - intros g p' Hg Hgl. destruct Hg as [-> | []]. rewrite Hl in Hgl. inversion Hgl; subst. exact Hprim.
 - intros g p' Hg Hgl. destruct Hg as [-> | []]. rewrite Hprim in Hgl. inversion Hgl; subst. exact Hl.
Qed.

Lemma FunEntry_none : forall f s m,
 prim_of_name f = None ->
 lookup f (gfuns s) = None ->
 (forall l, B.tget (B.sym_of_text f) (B.m_gfun m) <> Some (B.VClo l)) ->
 FunEntry f s m.
Proof.
 intros f s m Hprim Hl Hnone. unfold FunEntry. repeat split.
 - intros g ps b Hg Hgl. destruct Hg as [-> | []]. rewrite Hl in Hgl. discriminate Hgl.
 - intros g Hg Hgl l. destruct Hg as [-> | []]. apply Hnone.
 - intros g p Hg Hgl. destruct Hg as [-> | []]. rewrite Hl in Hgl. discriminate Hgl.
 - intros g p Hg Hgl. destruct Hg as [-> | []]. rewrite Hprim in Hgl. discriminate Hgl.
Qed.

(* ---------- locality: adding one definition to a validating store ---------- *)

(* The headline statement. If the callees ns validate in s, their bindings are
   unchanged in s', and f's own binding in s' has f's own code witness in the
   same machine, then f :: ns validate in s'. No hypothesis mentions any name
   outside f :: ns: unrelated definitions in s' may be absent, unvalidated, or
   redefined, and s may not contain f at all. *)
Lemma FunRelOn_add_user : forall ns f ps b s s' m,
 FunRelOn ns s m ->
 (forall g, In g ns -> lookup g (gfuns s') = lookup g (gfuns s)) ->
 prim_of_name f = None ->
 lookup f (gfuns s') = Some (FUser ps b) ->
 (exists l c caps,
   B.tget (B.sym_of_text f) (B.m_gfun m) = Some (B.VClo l) /\
   B.tget l (B.m_heap m) = Some (B.OClo c caps) /\
   B.code_arity c = N.of_nat (List.length ps) /\ B.code_entry c = None /\ CompFn c ps b) ->
 FunRelOn (f :: ns) s' m.
Proof.
 intros ns f ps b s s' m Hns He Hprim Hl Hw. apply FunRelOn_cons.
 - eapply FunEntry_user; eassumption.
 - eapply FunRelOn_store_ext; eassumption.
Qed.

Lemma FunRelOn_add_prim : forall ns f p s s' m,
 FunRelOn ns s m ->
 (forall g, In g ns -> lookup g (gfuns s') = lookup g (gfuns s)) ->
 prim_of_name f = Some p ->
 lookup f (gfuns s') = Some (FPrim p) ->
 FunRelOn (f :: ns) s' m.
Proof.
 intros ns f p s s' m Hns He Hprim Hl. apply FunRelOn_cons.
 - eapply FunEntry_prim; eassumption.
 - eapply FunRelOn_store_ext; eassumption.
Qed.

(* The same extension, stated against the store built by consing the new
   binding onto the old gfuns, as defun does (KLSemantics). Names in ns other
   than f keep their old lookup there; f itself is found at the head provided
   name equality is decided by text_eqb, which lookup uses. *)
Lemma FunRelOn_add_user_cons : forall ns f ps b s m,
 FunRelOn ns s m ->
 ~ In f ns ->
 prim_of_name f = None ->
 (exists l c caps,
   B.tget (B.sym_of_text f) (B.m_gfun m) = Some (B.VClo l) /\
   B.tget l (B.m_heap m) = Some (B.OClo c caps) /\
   B.code_arity c = N.of_nat (List.length ps) /\ B.code_entry c = None /\ CompFn c ps b) ->
 FunRelOn (f :: ns) (Store (heap s) (gvals s) ((f, FUser ps b) :: gfuns s)) m.
Proof.
 intros ns f ps b s m Hns Hnin Hprim Hw.
 eapply FunRelOn_add_user with (s := s); try eassumption.
 - intros g Hg. cbn [gfuns lookup]. destruct (text_eqb g f) eqn:E.
   + apply text_eqb_eq in E. subst. contradiction.
   + reflexivity.
 - cbn [gfuns lookup]. rewrite text_eqb_refl. reflexivity.
Qed.

End JitFunRelLocality.
