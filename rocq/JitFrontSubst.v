(* Shen/JIT v0.16 (source pin 9cde2bf541821cd09d3f0354a3f4a74f80798c62): a checker for
   one capture-avoiding substitution of an integer literal, the step shen-jit.lower.subst
   performs when inline-numbers sees an argument [const N] with (number? N) and N integral.
   The resolved term replaces free EVar x by ENum (NInt z). A lambda or let that binds x
   leaves its body unsubstitued (the let's value is still substituted). A freeze does not
   bind x. Named-call heads are not variables and are not replaced.

   PROVED (no axiom, nothing Admitted; both theorems are in Audit_Jit):
   - subst_int_sound: if x is not KLPort.id_key, x is outside g, e0 contains no EDefun,
     e0 is scoped in x :: g, and BOTH environments bind x to VNum (NInt z) while agreeing
     on g, then e0 and (subst x (ENum (NInt z)) e0) are related at ERel.
   - subst_int_chk_sound: the boolean checker subst_int_chk implies that ERel.
   The literal-substitution gap in JitFrontChainTest (rule_let_lit covers only
   (let X L X)) is this lemma: the literal goes under lambda and freeze, where the
   closure allocates a fresh id_key cell (KLPort.tagged_env). Substituting id_key is
   rejected, because the body would read that cell on the source and the integer on
   the target. The rejection is an under-approximation: every use of id_key is refused,
   not only a use under a closure.

   This is not KRef g e0 (subst ...). KRef would quantify over environments that bind
   x to something else. Both sides keep the binding x = z, including inside captured
   environments, so a closure that does not mention x still captures the same value.

   NOT PROVED, and not claimed:
   - JitFrontD.inline_site_sound_statement or bind_site_sound_statement (refuted in
     JitFrontInline; their statements are unchanged);
   - the guarded checkers inl_site_g and bind_site_g;
   - folding of + or - after substitution;
   - floating-point arguments (number? accepts them; this checker takes Z only);
   - substituting several parameters at once;
   - a parameter whose name is let or lambda on the unresolved Shen list (inline-numbers
     is not called in that case; the resolved expr has no keyword position to collide);
   - any expr containing EDefun (inlinable? does not feed a defun to subst; a defun body
     is closed by its parameters and does not capture the caller's x, so walking into it
     would change a different binding; the checker refuses the whole expr);
   - a count of v0.16 call sites. The old forecast of 447 is the v0.6 count of
     definitions that use =, not a measurement of integer-argument substitution.
     The v0.6 census of 30 integer-literal substitutions is not a v0.16 measurement.
     The v0.16 count is UNKNOWN.
*)
From Stdlib Require Import List ZArith NArith PArith Bool String Lia.
From Buri Require Import Observation KLSyntax KLValue KLSemantics KLPort JitBytecode JitProfile JitLowerRel JitLowerKont JitLowerPrim JitLowerStep JitLowerThm JitLowerCheck JitKRef JitKRefGround JitKRefBase JitKRefCompatClo JitKRefPrim JitKRefCompatCtl JitKRefCompatCall JitKRefFv JitKRefFund JitFrontCheck.
Import ListNotations.
Set Warnings "-notation-for-abbreviation".
Module JitFrontSubst.
Import Observation.Observation KLSyntax.KLSyntax KLValue.KLValue KLSemantics.KLSemantics KLPort.KLPort
 JitProfile.JitProfile JitLowerRel.JitLowerRel JitKRef.JitKRef JitFrontCheck.JitFrontCheck.

(* Capture-avoiding substitution of v for free occurrences of x, on resolved expr.
   EDefun is returned unchanged; subst_int_chk rejects any expr that contains one,
   so the soundness proof never uses that clause. *)
Fixpoint subst (x : name) (v : expr) (e : expr) : expr := match e with
 | EVar y => if text_eqb x y then v else EVar y
 | ELam y b => if text_eqb x y then ELam y b else ELam y (subst x v b)
 | ELet y a b => if text_eqb x y then ELet y (subst x v a) b else ELet y (subst x v a) (subst x v b)
 | EIf c a b => EIf (subst x v c) (subst x v a) (subst x v b)
 | EAnd a b => EAnd (subst x v a) (subst x v b)
 | EOr a b => EOr (subst x v a) (subst x v b)
 | ECond cl => ECond (map (fun p => (subst x v (fst p), subst x v (snd p))) cl)
 | ETrap a b => ETrap (subst x v a) (subst x v b)
 | EFreeze b => EFreeze (subst x v b)
 | EType b => EType (subst x v b)
 | EDefun f ps b => EDefun f ps b
 | EApp h args => EApp (subst x v h) (map (subst x v) args)
 | ECall f args => ECall f (map (subst x v) args)
 | ENum n => ENum n | EStr t => EStr t | ESym s => ESym s | EBool b => EBool b | ENil => ENil
 end.

Fixpoint has_defun (e : expr) : bool := match e with
 | EDefun _ _ _ => true
 | ELam _ b | EFreeze b | EType b => has_defun b
 | ELet _ a b | EAnd a b | EOr a b | ETrap a b => has_defun a || has_defun b
 | EIf c a b => has_defun c || has_defun a || has_defun b
 | ECond cl => existsb (fun p => has_defun (fst p) || has_defun (snd p)) cl
 | EApp h args => has_defun h || existsb has_defun args
 | ECall _ args => existsb has_defun args
 | ENum _ | EStr _ | ESym _ | EBool _ | ENil | EVar _ => false
 end.

(* x is not the closure-identity key, x is not already in g, e0 contains no defun,
   e0 is scoped once x is added, and e is exactly the integer substitution. *)
Definition subst_int_chk (g : list name) (x : name) (z : Z) (e0 e : expr) : bool :=
 negb (text_eqb x id_key) && negb (bound g x) && negb (has_defun e0) && scoped (x :: g) e0
 && expr_eqb e (subst x (ENum (NInt z)) e0).

Lemma bound_false : forall g x, bound g x = false -> ~ In x g.
Proof.
 intros g x H I. unfold bound in H.
 assert (T : existsb (text_eqb x) g = true).
 { apply existsb_exists. exists x. split; [exact I|apply text_eqb_refl]. }
 congruence.
Qed.

Lemma forallb_Forall' : forall {A} (p : A -> bool) l, forallb p l = true -> Forall (fun x => p x = true) l.
Proof. intros A p l H. apply Forall_forall. intros x I. exact (proj1 (forallb_forall p l) H x I). Qed.

Lemma existsb_false_Forall : forall {A} (p : A -> bool) l, existsb p l = false -> Forall (fun x => p x = false) l.
Proof.
 intros A p l H. apply Forall_forall. intros x I. destruct (p x) eqn:E; [|reflexivity].
 assert (T : existsb p l = true) by (apply existsb_exists; exists x; split; assumption).
 congruence.
Qed.

Lemma incl_cons_swap : forall (y x : name) (g : list name), incl (y :: x :: g) (x :: y :: g).
Proof.
 intros y x g. apply incl_cons; [apply in_cons, in_eq|].
 apply incl_cons; [apply in_eq|]. apply incl_tl, incl_tl, incl_refl.
Qed.

Lemma incl_bind_tag : forall (y x : name) (g : list name), incl (y :: x :: g) (x :: y :: id_key :: g).
Proof.
 intros y x g. apply incl_cons; [apply in_cons, in_eq|].
 apply incl_cons; [apply in_eq|]. apply incl_tl, incl_tl, incl_tl, incl_refl.
Qed.

Lemma incl_shadow_tag : forall (x : name) (g : list name), incl (x :: x :: g) (x :: id_key :: g).
Proof.
 intros x g. apply incl_cons; [apply in_eq|].
 apply incl_cons; [apply in_eq|]. apply incl_tl, incl_tl, incl_refl.
Qed.

Lemma incl_frz_tag : forall (x : name) (g : list name), incl (x :: g) (x :: id_key :: g).
Proof. intros x g. apply incl_cons; [apply in_eq|]. apply incl_tl, incl_tl, incl_refl. Qed.

Lemma incl_let_shadow : forall (x : name) (g : list name), incl (x :: x :: g) (x :: g).
Proof.
 intros x g. apply incl_cons; [apply in_eq|]. apply incl_cons; [apply in_eq|]. apply incl_tl, incl_refl.
Qed.

Lemma scoped_incl : forall e g g', incl g g' -> scoped g e = true -> scoped g' e = true.
Proof.
 induction e as [n|t|s|bo| |x|x b IHb|x a b IHa IHb|c a b IHc IHa IHb|a b IHa IHb|a b IHa IHb
   |cl IHcl|a b IHa IHb|b IHb|b IHb|f ps b IHb|h args IHh IHargs|f args IHargs]
   using JitKRefFv.JitKRefFv.expr_ind'; intros g g' Ic S; cbn in S |- *.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - apply JitKRefFv.JitKRefFv.bound_In in S. unfold bound. apply existsb_exists. exists x. split; [apply Ic; exact S|apply text_eqb_refl].
 - eapply IHb; [apply incl_cons; [apply in_eq|apply incl_tl; exact Ic]|exact S].
 - apply andb_prop in S as [Sa Sb]. apply andb_true_iff. split.
   + eapply IHa; eassumption.
   + eapply IHb; [apply incl_cons; [apply in_eq|apply incl_tl; exact Ic]|exact Sb].
 - apply andb_prop in S as [S Sb]. apply andb_prop in S as [Sc Sa].
   apply andb_true_iff. split; [apply andb_true_iff; split|].
   + eapply IHc; eassumption.
   + eapply IHa; eassumption.
   + eapply IHb; eassumption.
 - apply andb_prop in S as [Sa Sb]. apply andb_true_iff. split; [eapply IHa|eapply IHb]; eassumption.
 - apply andb_prop in S as [Sa Sb]. apply andb_true_iff. split; [eapply IHa|eapply IHb]; eassumption.
 - revert g g' Ic S IHcl.
   induction cl as [|[c b] cl IH]; intros g g' Ic S IHcl; cbn in S |- *; [reflexivity|].
   apply andb_prop in S as [S Sg]. apply andb_prop in S as [Sc Sb].
   inversion IHcl as [|? ? Hp Htl]; subst. destruct Hp as [Hc Hb].
   apply andb_true_iff. split; [apply andb_true_iff; split|].
   + eapply Hc; [exact Ic|exact Sc].
   + eapply Hb; [exact Ic|exact Sb].
   + eapply IH; [exact Ic|exact Sg|exact Htl].
 - apply andb_prop in S as [Sa Sb]. apply andb_true_iff. split; [eapply IHa|eapply IHb]; eassumption.
 - eapply IHb; eassumption.
 - eapply IHb; eassumption.
 - exact S.
 - apply andb_prop in S as [Sh Sa]. apply andb_true_iff. split.
   + eapply IHh; eassumption.
   + rewrite forallb_forall in Sa |- *. intros a Ia.
     eapply (proj1 (Forall_forall _ _) IHargs a Ia); [exact Ic|exact (Sa a Ia)].
 - rewrite forallb_forall in S |- *. intros a Ia.
   eapply (proj1 (Forall_forall _ _) IHargs a Ia); [exact Ic|exact (S a Ia)].
Qed.

(* ======================= environments that bind x to the integer ======================= *)
Section Alpha.
Variables (sealed : list name) (D : list (name * fundef)).
Notation VRel := (JitKRef.JitKRef.VRel sealed D).
Notation ERel := (JitKRef.JitKRef.ERel sealed D).
Notation D_wf := (JitKRef.JitKRef.D_wf sealed D).
Notation fund_below := (JitKRef.JitKRef.fund_below sealed D).
Notation prim_compat_statement := (JitKRef.JitKRef.prim_compat_statement sealed D).

(* x is not id_key and not in g. Both environments bind it to the same integer.
   g is related. Names outside g, and the binding of x, are not part of EnvRel. *)
Definition SubEnv (k : nat) (w : world) (x : name) (z : Z) (g : list name) (rho0 rho : lenv) : Prop :=
 text_eqb x id_key = false /\ ~ In x g /\
 lookup x rho0 = Some (VNum (NInt z)) /\ lookup x rho = Some (VNum (NInt z)) /\
 EnvRel_with (VRel k) w g rho0 rho.

Lemma SubEnv_mono : forall k j w w' x z g r0 r, (j <= k)%nat -> wext w w' ->
 SubEnv k w x z g r0 r -> SubEnv j w' x z g r0 r.
Proof.
 intros k j w w' x z g r0 r L W (Eid & Nx & L0 & Lx & HE).
 split; [exact Eid|split; [exact Nx|split; [exact L0|split; [exact Lx|]]]].
 eapply JitKRefBase.JitKRefBase.EnvRel_mono; [exact L|exact W|exact HE].
Qed.

Lemma SubEnv_push : forall k w x z g rho0 rho y v0 v, text_eqb x y = false -> VRel k w v0 v ->
 SubEnv k w x z g rho0 rho -> SubEnv k w x z (y :: g) ((y, v0) :: rho0) ((y, v) :: rho).
Proof.
 intros k w x z g rho0 rho y v0 v Exy HV (Eid & Nx & L0 & Lx & HE).
 split; [exact Eid|]. split.
 - intros [E|I]; [|exact (Nx I)]. apply text_eqb_neq in Exy. congruence.
 - cbn [lookup]. rewrite Exy. split; [exact L0|split; [exact Lx|]].
   apply (JitKRefCompatCtl.JitKRefCompatCtl.env_cons sealed D k w g y rho0 rho v0 v HE HV).
Qed.

Definition subst_at (k : nat) : Prop :=
 forall w x z g rho0 rho e0, wf_world w -> SubEnv k w x z g rho0 rho ->
  has_defun e0 = false -> scoped (x :: g) e0 = true ->
  ERel k w rho0 e0 rho (subst x (ENum (NInt z)) e0).
Definition subst_below (k : nat) : Prop := forall j, (j < k)%nat -> subst_at j.

Lemma below_rel : forall k w x z g rho0 rho e0, subst_below k -> wf_world w -> SubEnv k w x z g rho0 rho ->
 has_defun e0 = false -> scoped (x :: g) e0 = true ->
 forall j w', (j < k)%nat -> wext w w' -> ERel j w' rho0 e0 rho (subst x (ENum (NInt z)) e0).
Proof.
 intros k w x z g rho0 rho e0 AB Ww SE Hd Sc j w' L W.
 apply (AB j L w' x z g rho0 rho e0); [apply W| |exact Hd|exact Sc].
 apply (SubEnv_mono k j w w' x z g rho0 rho); [lia|exact W|exact SE].
Qed.

Lemma args_rel : forall k w x z g rho0 rho args, subst_below k -> wf_world w -> SubEnv k w x z g rho0 rho ->
 existsb has_defun args = false -> forallb (scoped (x :: g)) args = true ->
 Forall2 (fun a0 a => forall j w', (j < k)%nat -> wext w w' -> ERel j w' rho0 a0 rho a)
   args (map (subst x (ENum (NInt z))) args).
Proof.
 intros k w x z g rho0 rho args AB Ww SE. induction args as [|a args IH]; intros Hd Sc; cbn [map]; [constructor|].
 cbn [existsb forallb] in Hd, Sc. apply orb_false_iff in Hd as [Ha Hr]. apply andb_prop in Sc as [Sa Sr].
 constructor.
 - intros j w' L W. apply (below_rel k w x z g rho0 rho a AB Ww SE Ha Sa j w' L W).
 - apply IH; assumption.
Qed.

Section Hyps.
Hypothesis FB : forall k, fund_below k.
Hypothesis PC : prim_compat_statement.

Theorem subst_step : forall k, subst_below k -> subst_at k.
Proof.
 intros k AB w x z g rho0 rho e0. revert w x z g rho0 rho.
 induction e0 as [n|t|s|bo| |yv|yv b0 IHb|yv a0 b0 IHa IHb|c0 a0 b0 IHc IHa IHb|a0 b0 IHa IHb|a0 b0 IHa IHb
   |cl0 IHcl|a0 b0 IHa IHb|b0 IHb|b0 IHb|f ps b0 _|h0 args0 IHh IHargs|f args0 IHargs]
   using JitKRefFv.JitKRefFv.expr_ind'; intros w x z g rho0 rho Ww SE Hd Sc;
   cbn [subst has_defun scoped] in Hd, Sc |- *.
 - eapply (JitKRefFund.JitKRefFund.ERel_lit sealed D); reflexivity.
 - eapply (JitKRefFund.JitKRefFund.ERel_lit sealed D); reflexivity.
 - eapply (JitKRefFund.JitKRefFund.ERel_lit sealed D); reflexivity.
 - eapply (JitKRefFund.JitKRefFund.ERel_lit sealed D); reflexivity.
 - eapply (JitKRefFund.JitKRefFund.ERel_lit sealed D); reflexivity.
 - (* variable *)
   pose proof SE as SEp. destruct SE as (Eid & Nx & L0 & Lx & HE).
   destruct (text_eqb x yv) eqn:Ex.
   + apply text_eqb_eq in Ex. subst yv.
     eapply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_sval sealed D); [exact L0|reflexivity|].
     apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D k w (ENum (NInt z)) (VNum (NInt z))). reflexivity.
   + apply JitKRefFv.JitKRefFv.bound_In in Sc. destruct Sc as [Ey|Iy].
     * rewrite <- Ey in Ex. rewrite text_eqb_refl in Ex. discriminate.
     * destruct (HE yv Iy) as (v0 & v & E0 & E & HV).
       eapply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_sval sealed D); [exact E0|exact E|exact HV].
 - (* lambda *)
   pose proof SE as SEp. destruct SE as (Eid & Nx & L0 & Lx & HE).
   destruct (text_eqb x yv) eqn:Ex.
   + apply text_eqb_eq in Ex. subst yv.
     apply (JitKRefCompatClo.JitKRefCompatClo.lam_core sealed D).
     intros j w' l0 l a0 a Lj W I HA.
     apply (FB (S j) j ltac:(lia) w' (x :: id_key :: g)
       ((x, a0) :: (id_key, VVec l0) :: rho0) ((x, a) :: (id_key, VVec l) :: rho) b0); [apply W| |].
     * apply (JitKRefCompatCtl.JitKRefCompatCtl.env_cons sealed D j w' (id_key :: g) x
         ((id_key, VVec l0) :: rho0) ((id_key, VVec l) :: rho) a0 a); [|exact HA].
       apply (JitKRefCompatClo.JitKRefCompatClo.EnvRel_tagged sealed D j w' g rho0 rho l0 l); [|exact I].
       eapply (JitKRefBase.JitKRefBase.EnvRel_mono sealed D k j w w'); [lia|exact W|exact HE].
     * apply JitKRefFv.JitKRefFv.fv_scope_of_scoped.
       apply (scoped_incl b0 (x :: x :: g) (x :: id_key :: g)); [apply incl_shadow_tag|exact Sc].
   + apply (JitKRefCompatClo.JitKRefCompatClo.lam_core sealed D).
     intros j w' l0 l a0 a Lj W I HA.
     apply (AB j Lj w' x z (yv :: id_key :: g)
       ((yv, a0) :: (id_key, VVec l0) :: rho0) ((yv, a) :: (id_key, VVec l) :: rho) b0); [apply W| |exact Hd|].
     * apply SubEnv_push; [exact Ex|exact HA|].
       apply SubEnv_push; [exact Eid|apply (JitKRefCompatClo.JitKRefCompatClo.VRel_vec sealed D j w' l0 l I)|].
       apply (SubEnv_mono k j w w' x z g rho0 rho); [lia|exact W|exact SEp].
     * apply (scoped_incl b0 (yv :: x :: g) (x :: yv :: id_key :: g)); [apply incl_bind_tag|exact Sc].
 - (* let *)
   apply orb_false_iff in Hd as [Hda Hdb]. apply andb_prop in Sc as [Sa Sb].
   pose proof SE as SEp. destruct SE as (Eid & Nx & L0 & Lx & HE).
   destruct (text_eqb x yv) eqn:Ex.
   + apply text_eqb_eq in Ex. subst yv.
     apply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_let sealed D); [eapply IHa; [exact Ww|exact SEp|exact Hda|exact Sa]|].
     intros j w' v0 v Lje W HV.
     apply (FB (S k) j ltac:(lia) w' (x :: g) ((x, v0) :: rho0) ((x, v) :: rho) b0); [apply W| |].
     * apply (JitKRefCompatCtl.JitKRefCompatCtl.env_cons sealed D j w' g x rho0 rho v0 v); [|exact HV].
       eapply (JitKRefBase.JitKRefBase.EnvRel_mono sealed D k j w w'); [exact Lje|exact W|exact HE].
     * apply JitKRefFv.JitKRefFv.fv_scope_of_scoped.
       apply (scoped_incl b0 (x :: x :: g) (x :: g)); [apply incl_let_shadow|exact Sb].
   + apply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_let sealed D); [eapply IHa; [exact Ww|exact SEp|exact Hda|exact Sa]|].
     intros j w' v0 v Lje W HV.
     assert (SEb : SubEnv j w' x z (yv :: g) ((yv, v0) :: rho0) ((yv, v) :: rho)).
     { apply SubEnv_push; [exact Ex|exact HV|]. eapply SubEnv_mono; [exact Lje|exact W|exact SEp]. }
     destruct (Nat.eq_dec j k) as [->|Ne].
     * eapply IHb; [apply W|exact SEb|exact Hdb|].
       apply (scoped_incl b0 (yv :: x :: g) (x :: yv :: g)); [apply incl_cons_swap|exact Sb].
     * apply (AB j ltac:(lia) w' x z (yv :: g) ((yv, v0) :: rho0) ((yv, v) :: rho) b0);
         [apply W|exact SEb|exact Hdb|].
       apply (scoped_incl b0 (yv :: x :: g) (x :: yv :: g)); [apply incl_cons_swap|exact Sb].
 - (* if *)
   apply orb_false_iff in Hd as [Hd Hb]. apply orb_false_iff in Hd as [Hc Ha].
   apply andb_prop in Sc as [S Sb]. apply andb_prop in S as [Sc Sa].
   apply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_if sealed D);
     [eapply IHc|eapply IHa|eapply IHb]; try assumption; exact Ww; exact SE.
 - apply orb_false_iff in Hd as [Ha Hb]. apply andb_prop in Sc as [Sa Sb].
   apply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_and sealed D); [eapply IHa|eapply IHb]; try assumption; exact Ww; exact SE.
 - apply orb_false_iff in Hd as [Ha Hb]. apply andb_prop in Sc as [Sa Sb].
   apply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_or sealed D); [eapply IHa|eapply IHb]; try assumption; exact Ww; exact SE.
 - (* cond *)
   apply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_cond sealed D).
   rewrite JitKRefFv.JitKRefFv.scoped_cond in Sc. apply forallb_Forall' in Sc. apply existsb_false_Forall in Hd.
   revert Hd Sc IHcl. induction cl0 as [|[c0 b0] cl0 IH]; intros Hd Sc IHcl; cbn [map]; [constructor|].
   inversion Hd as [|? ? H0 Htail]; subst. apply orb_false_iff in H0 as [Hc0 Hb0].
   inversion Sc as [|? ? Sp St]; subst. cbn [fst snd] in Sp. apply andb_prop in Sp as [Sc0 Sb0].
   inversion IHcl as [|? ? Hp Hrest]; subst. destruct Hp as [Hc Hb].
   constructor; [split|].
   + eapply Hc; [exact Ww|exact SE|exact Hc0|exact Sc0].
   + eapply Hb; [exact Ww|exact SE|exact Hb0|exact Sb0].
   + apply IH; assumption.
 - (* trap *)
   apply orb_false_iff in Hd as [Ha Hb]. apply andb_prop in Sc as [Sa Sb].
   apply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_trap sealed D);
     [exact (JitKRefCompatCtl.JitKRefCompatCtl.AppExn_fb sealed D k (FB k))|eapply IHa|eapply IHb];
     try assumption; exact Ww; exact SE.
 - (* freeze *)
   pose proof SE as SEp. destruct SE as (Eid & Nx & L0 & Lx & HE).
   apply (JitKRefCompatClo.JitKRefCompatClo.frz_core sealed D).
   intros j w' l0 l Lj W I.
   apply (AB j Lj w' x z (id_key :: g) ((id_key, VVec l0) :: rho0) ((id_key, VVec l) :: rho) b0);
     [apply W| |exact Hd|].
   + apply SubEnv_push; [exact Eid|apply (JitKRefCompatClo.JitKRefCompatClo.VRel_vec sealed D j w' l0 l I)|].
     apply (SubEnv_mono k j w w' x z g rho0 rho); [lia|exact W|exact SEp].
   + apply (scoped_incl b0 (x :: g) (x :: id_key :: g)); [apply incl_frz_tag|exact Sc].
 - eapply (JitKRefCompatCtl.JitKRefCompatCtl.ERel_type sealed D). eapply IHb; eassumption.
 - discriminate.
 - (* application: the head and the arguments run strictly below k *)
   apply andb_prop in Sc as [Sh Sargs]. apply orb_false_iff in Hd as [Hh Hargs].
   apply (JitKRefCompatClo.JitKRefCompatClo.compat_app_core sealed D); [exact (FB k)|exact PC| |].
   + intros j w' L W. apply (below_rel k w x z g rho0 rho h0 AB Ww SE Hh Sh j w' L W).
   + apply (args_rel k w x z g rho0 rho args0 AB Ww SE Hargs Sargs).
 - apply (JitKRefCompatCall.JitKRefCompatCall.compat_call_core sealed D); [exact (FB k)|exact PC|].
   apply (args_rel k w x z g rho0 rho args0 AB Ww SE Hd Sc).
Qed.

Theorem subst_all : forall k, subst_at k.
Proof.
 assert (B : forall k, subst_below k).
 { induction k as [|k IH]; intros j L; [lia|]. destruct (Nat.eq_dec j k) as [->|Ne].
   - apply subst_step. exact IH.
   - apply IH. lia. }
 intros k. apply (B (S k)). lia.
Qed.

Theorem subst_int_sound_of : forall x z g e0, text_eqb x id_key = false -> bound g x = false ->
 has_defun e0 = false -> scoped (x :: g) e0 = true ->
 forall k w rho0 rho, wf_world w -> EnvRel_with (VRel k) w g rho0 rho ->
 lookup x rho0 = Some (VNum (NInt z)) -> lookup x rho = Some (VNum (NInt z)) ->
 ERel k w rho0 e0 rho (subst x (ENum (NInt z)) e0).
Proof.
 intros x z g e0 Eid Bx Hd Sc k w rho0 rho Ww HE L0 Lx.
 apply (subst_all k w x z g rho0 rho e0 Ww); [|exact Hd|exact Sc].
 split; [exact Eid|split; [apply bound_false; exact Bx|split; [exact L0|split; [exact Lx|exact HE]]]].
Qed.

Theorem subst_int_chk_sound_of : forall g x z e0 e, subst_int_chk g x z e0 e = true ->
 forall k w rho0 rho, wf_world w -> EnvRel_with (VRel k) w g rho0 rho ->
 lookup x rho0 = Some (VNum (NInt z)) -> lookup x rho = Some (VNum (NInt z)) ->
 ERel k w rho0 e0 rho e.
Proof.
 intros g x z e0 e H k w rho0 rho Ww HE L0 Lx.
 unfold subst_int_chk in H.
 apply andb_prop in H as [H He]. apply andb_prop in H as [H Hs].
 apply andb_prop in H as [H Hd]. apply andb_prop in H as [Hi Hb].
 apply negb_true_iff in Hi, Hb, Hd. apply expr_eqb_eq in He. subst e.
 apply (subst_int_sound_of x z g e0 Hi Hb Hd Hs k w rho0 rho Ww HE L0 Lx).
Qed.
End Hyps.
End Alpha.

Theorem subst_int_sound : forall sealed D x z g e0, D_wf sealed D -> text_eqb x id_key = false ->
 bound g x = false -> has_defun e0 = false -> scoped (x :: g) e0 = true ->
 forall k w rho0 rho, wf_world w -> EnvRel_with (VRel sealed D k) w g rho0 rho ->
 lookup x rho0 = Some (VNum (NInt z)) -> lookup x rho = Some (VNum (NInt z)) ->
 ERel sealed D k w rho0 e0 rho (subst x (ENum (NInt z)) e0).
Proof.
 intros sealed D x z g e0 Dw.
 apply (subst_int_sound_of sealed D
   (JitKRefFv.JitKRefFv.fund_below_all sealed D (JitKRefFund.JitKRefFund.fund_step sealed D Dw))
   (JitKRefPrim.JitKRefPrim.prim_compat sealed D)).
Qed.

Theorem subst_int_chk_sound : forall sealed D g x z e0 e, D_wf sealed D -> subst_int_chk g x z e0 e = true ->
 forall k w rho0 rho, wf_world w -> EnvRel_with (VRel sealed D k) w g rho0 rho ->
 lookup x rho0 = Some (VNum (NInt z)) -> lookup x rho = Some (VNum (NInt z)) ->
 ERel sealed D k w rho0 e0 rho e.
Proof.
 intros sealed D g x z e0 e Dw.
 apply (subst_int_chk_sound_of sealed D
   (JitKRefFv.JitKRefFv.fund_below_all sealed D (JitKRefFund.JitKRefFund.fund_step sealed D Dw))
   (JitKRefPrim.JitKRefPrim.prim_compat sealed D)).
Qed.

(* Syntax witnesses. vm_compute only: not the ERel theorem, and not a site count. *)
Definition nx : name := kw "x".
Definition ny : name := kw "y".
Example subst_free : subst nx (ENum (NInt 5)) (EVar nx) = ENum (NInt 5).
Proof. vm_compute. reflexivity. Qed.
Example subst_shadow_lam : subst nx (ENum (NInt 5)) (ELam nx (EVar nx)) = ELam nx (EVar nx).
Proof. vm_compute. reflexivity. Qed.
Example subst_under_lam : subst nx (ENum (NInt 5)) (ELam ny (EVar nx)) = ELam ny (ENum (NInt 5)).
Proof. vm_compute. reflexivity. Qed.
Example subst_under_freeze :
 subst nx (ENum (NInt 5)) (EFreeze (EApp (EVar nx) [EVar ny]))
 = EFreeze (EApp (ENum (NInt 5)) [EVar ny]).
Proof. vm_compute. reflexivity. Qed.
Example subst_let_shadow :
 subst nx (ENum (NInt 5)) (ELet nx (EVar nx) (EVar nx)) = ELet nx (ENum (NInt 5)) (EVar nx).
Proof. vm_compute. reflexivity. Qed.
Example chk_under_lam :
 subst_int_chk [] nx 5 (ELam ny (EVar nx)) (ELam ny (ENum (NInt 5))) = true.
Proof. vm_compute. reflexivity. Qed.
Example chk_rejects_id_key :
 subst_int_chk [] id_key 5 (EVar id_key) (ENum (NInt 5)) = false.
Proof. vm_compute. reflexivity. Qed.
Example chk_rejects_defun :
 subst_int_chk [] nx 5 (EDefun nx [] (EVar nx)) (EDefun nx [] (ENum (NInt 5))) = false.
Proof. vm_compute. reflexivity. Qed.
End JitFrontSubst.
