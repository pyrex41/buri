(* Shen/JIT Phase 2, paint (inline-int-arg experiment): a proved checker for lower.shen's
   substitution of INTEGER arguments into an inlined callee body -- the SInt case of
   JitFrontD.inl_eq / JitFrontD.peel (inline-numbers), isolated from SFrozen (thaw-with),
   from folding (fold = true) and from the depth cut, which this checker rejects by
   construction: it has no case for them.

   Where this sits. JitFrontD.inl_site decides a whole inline site (5360 alpha / 24 integer /
   22 thaw / 18 cut / 6 fold-only on the D00 census, a count, not proof), and
   JitFrontD.inline_site_sound_statement is NOT proved: JitFrontInline refutes it as written
   (inline_site_unsound; a frozen argument reading KLPort.id_key). Integer arguments carry no
   term, hence no free name and no id_key, so the integer-only fragment does not meet that
   counterexample. This file proves the body-level half of it and names the other half as
   one gap (subst_int_lets_gap below).

   PROVED HERE:
   - inl_sint_num, inl_fold_sval, inl_letdo_parts, inl_depth_cut_shape : boolean
     readings of inl_eq's rows.
   - kref_sint : KRef for (let p (ENum z) (EVar p)) against (ENum z), the let form of SInt.
     kref_sint_of_inl reads that off an accepting inl_eq SInt row.
   - srun_fold_add : a call of + on two small numerals, + being PAdd in the store, reaches
     the sum in silent steps.
   - kref_do_second : a kernel do of two numerals refines to the second numeral.
   - kref_let_discard : a let of a numeral whose body is a numeral refines to that body.
   - kref_let_do_lits : that same let refines to the kernel do of the two numerals.
     KRef is not transitive, so this is proved by stepping the first argument together
     and then the do frame, not by composing the two theorems above.
   - kref_let_do : the same shape for any two parts already in KRef, when the binder is
     not in the scope. kref_let_do_num is the numeral-argument case (do(2, q)): the first
     part is a numeral by KRef_refl and the body is whatever KRef is already known.
   - kref_cut_one_num : a one-parameter depth cut whose argument is a numeral.
   - kref_cut_two_num : the same with two numeral arguments. The second is evaluated
     under the call frame that already holds the first, then aeq_sound relates the body.
     A call with more than two parameters is still open.
   - chk_inline_int_sound : a pair (subst_int sg e0, e) the checker accepts is in KRef, for
     every sealed and D meeting D_wf. This is JitFrontInline.aeq_sound applied to the
     substituted body: the checker's own work is subst_int (below), the alpha check is
     JitFrontD.aeq, already proved. No transitivity of KRef is used.
   - Examples pinning subst_int and the checker (tests, not evidence of anything general):
     substitution, a wrong constant rejected, shadowing by a lambda binder, and no
     substitution of id_key under a freeze (the JitFrontInline counterexample's name).

   NOT PROVED HERE (the one gap):
   - subst_int_lets_gap (Admitted): that the let-chain binding each substituted parameter
     to its integer (lets_int, the shape a call site / peel's kept lets give the body)
     refines to the substituted body. That is the general substitution-of-a-literal lemma
     under closures, which JitFrontChainTest's header records no file proves. Until it is
     proved, chk_inline_int_sound is a theorem about the substituted body, NOT about a
     call (ECall f args0) and NOT about JitFrontD.inline_site_sound_statement: no validated
     definition count changes, and the ~447 dependents in TODO.md remain a forecast,
     not a measurement made here.

   No Axiom command. Exactly one Admitted (subst_int_lets_gap), with its gap in one line. *)
From Stdlib Require Import List ZArith NArith PArith Bool String Lia.
From Buri Require Import Observation KLSyntax KLValue KLSemantics KLPort JitBytecode JitLowerRel JitLowerStep JitKRef JitKRefBase JitKRefCompatCtl JitKRefFund JitFrontD JitFrontInline JitFrontChainTest.
Import ListNotations.
Set Warnings "-notation-for-abbreviation".
Module JitFrontInlineInt.
Import Observation.Observation KLSyntax.KLSyntax KLValue.KLValue KLSemantics.KLSemantics KLPort.KLPort
 JitLowerRel.JitLowerRel JitKRef.JitKRef.
Module F := JitFrontD.JitFrontD.
Module K := JitKRef.JitKRef.

(* ======================= integer substitution (lower.shen's SInt case) ======================= *)
(* An integer substitution: parameter names to the integer constants lower.shen put in their
   place (JitFrontD.sarg's SInt, with the SFrozen case dropped). *)
Definition isg := list (name * Z).
Definition dom (sg : isg) : list name := map fst sg.

Definition remove (x : name) (sg : isg) : isg :=
 filter (fun q => negb (text_eqb (fst q) x)) sg.
Definition remove_all (xs : list name) (sg : isg) : isg :=
 fold_right (fun x acc => remove x acc) sg xs.

(* subst_int sg e: e with each free occurrence of a substituted name replaced by its integer
   constant. A binder of the same name shadows the substitution in its body (ELam, ELet's
   body, EDefun's parameters), and KLPort.id_key is removed under ELam and EFreeze: inside a
   closure that name is the closure's own identity cell (KLPort.tagged_env), never a
   parameter, so substituting there would be the JitFrontInline counterexample's mistake. *)
Fixpoint subst_int (sg : isg) (e : expr) : expr := match e with
 | EVar x => match lookup x sg with Some z => ENum (NInt z) | None => EVar x end
 | ELam x b => ELam x (subst_int (remove x (remove id_key sg)) b)
 | ELet x a b => ELet x (subst_int sg a) (subst_int (remove x sg) b)
 | EIf c a b => EIf (subst_int sg c) (subst_int sg a) (subst_int sg b)
 | EAnd a b => EAnd (subst_int sg a) (subst_int sg b)
 | EOr a b => EOr (subst_int sg a) (subst_int sg b)
 | ECond cl => ECond (map (fun p => (subst_int sg (fst p), subst_int sg (snd p))) cl)
 | ETrap a h => ETrap (subst_int sg a) (subst_int sg h)
 | EFreeze b => EFreeze (subst_int (remove id_key sg) b)
 | EType a => EType (subst_int sg a)
 | EDefun f ps b => EDefun f ps (subst_int (remove_all ps (remove id_key sg)) b)
 | EApp h args => EApp (subst_int sg h) (map (subst_int sg) args)
 | ECall f args => ECall f (map (subst_int sg) args)
 | _ => e end.

(* The let-chain that binds the substituted parameters to their integers around e, outermost
   first: the source shape subst_int is claimed (in the gap) to refine from. *)
Definition lets_int (sg : isg) (e : expr) : expr :=
 fold_right (fun q acc => ELet (fst q) (ENum (NInt (snd q))) acc) e sg.

(* ======================= the checker ======================= *)
(* chk_inline_int sg g e0 e: e is what lower.shen's integer substitution made of the callee
   body e0, checked in target scope g. Decided by: the substitution's names are distinct and
   disjoint from g (a substituted name still free in g would be read from the target's
   environment, not from the call); the substituted body is scoped in g; and it is
   alpha-equivalent (JitFrontD.aeq, proved sound in JitFrontInline) to e. Nothing else is
   accepted: a frozen argument, a folded + or -, or a depth cut makes subst_int / aeq reject
   the shape they would need, because this checker has no case that introduces them. *)
Definition chk_inline_int (sg : isg) (g : list name) (e0 e : expr) : bool :=
 nodupb (dom sg) && F.disjoint (dom sg) g && K.scoped g (subst_int sg e0)
 && F.aeq [] (subst_int sg e0) e.

Theorem chk_inline_int_sound : forall sealed D, K.D_wf sealed D ->
 forall sg g e0 e, chk_inline_int sg g e0 e = true -> K.KRef sealed D g (subst_int sg e0) e.
Proof.
 intros sealed D Dw sg g e0 e H. unfold chk_inline_int in H.
 apply andb_true_iff in H as [H Ha]. apply andb_true_iff in H as [H Hs].
 apply andb_true_iff in H as [_ _].
 exact (JitFrontInline.JitFrontInline.aeq_sound sealed D g (subst_int sg e0) e Dw Hs Ha).
Qed.

(* inl_eq's SInt row, as a boolean fact: a free parameter mapped to SInt z is accepted
   against ENum z' only when the integers are equal. No KRef. *)
Lemma inl_sint_num : forall fuel fold letdo D sg rn p z z',
 F.free_in rn p = true -> lookup p sg = Some (F.SInt z) ->
 F.inl_eq (S fuel) fold letdo D sg rn (EVar p) (ENum (NInt z')) = true -> z = z'.
Proof.
 intros fuel fold letdo D sg rn p z z' Hf Hl H.
 simpl in H. rewrite Hf, Hl in H. apply Z.eqb_eq. exact H.
Qed.

(* SInt as KRef, in the shape already proved for a literal let: (let p z p) refines to the
   numeral. inl_eq accepts the bare variable only because the site has already decided p is
   that integer; a bare EVar p does not refine to one numeral in every environment related
   on g. *)
Theorem kref_sint : forall sealed D g p z, K.D_wf sealed D ->
 K.KRef sealed D g (ELet p (ENum (NInt z)) (EVar p)) (ENum (NInt z)).
Proof.
 intros sealed D g p z Dw k w rho0 rho W HE.
 pose proof (JitKRefCompatCtl.JitKRefCompatCtl.compat_lit sealed D g (ENum (NInt z)) (VNum (NInt z)) eq_refl
   k w rho0 rho W HE) as He.
 apply (JitKRefBase.JitKRefBase.ERel_anti_let sealed D k w p (ENum (NInt z)) (EVar p) (VNum (NInt z)) rho0 rho (ENum (NInt z))); [reflexivity|].
 unfold K.ERel in *.
 intros j L w' Ww K0 K HK s0 s HS. specialize (He j L w' Ww K0 K HK s0 s HS).
 apply (JitFrontChainTest.JitFrontChainTest.obs_same_next sealed j w'
   (Cfg (Eval ((p, VNum (NInt z)) :: rho0) (EVar p)) K0 s0)
   (Cfg (Eval rho0 (ENum (NInt z))) K0 s0)
   (Cfg (Eval rho (ENum (NInt z))) K s)); try reflexivity.
 - cbn. rewrite text_eqb_refl. reflexivity.
 - intros v' s' Eq. discriminate.
 - exact He.
Qed.

Corollary kref_sint_of_inl : forall sealed D g fuel fold letdo sg rn p z z',
 K.D_wf sealed D -> F.free_in rn p = true -> lookup p sg = Some (F.SInt z) ->
 F.inl_eq (S fuel) fold letdo D sg rn (EVar p) (ENum (NInt z')) = true ->
 K.KRef sealed D g (ELet p (ENum (NInt z)) (EVar p)) (ENum (NInt z')).
Proof.
 intros sealed D g fuel fold letdo sg rn p z z' Dw Hf Hl Hi.
 rewrite (inl_sint_num fuel fold letdo D sg rn p z z' Hf Hl Hi).
 exact (kref_sint sealed D g p z' Dw).
Qed.

(* Two small integers are inside the fixnum range, and so is their sum or difference.
   sval's cut is |z| < 10^9; jit_rules rejects a result outside fix_min..fix_max. *)
Lemma small_op_in_range : forall sealed (op : Z -> Z -> Z) x y,
 (forall a b, (Z.abs a < 1000000000)%Z -> (Z.abs b < 1000000000)%Z ->
    (Z.abs (op a b) < 2000000000)%Z) ->
 F.small x = true -> F.small y = true ->
 in_range (JitProfile.JitProfile.jit_rules sealed) (op x y) = true.
Proof.
 intros sealed op x y Hop Hx Hy.
 unfold F.small in Hx, Hy. apply Z.ltb_lt in Hx. apply Z.ltb_lt in Hy.
 unfold in_range. cbn.
 apply andb_true_intro; split; apply Z.leb_le;
   pose proof (Hop x y Hx Hy) as Ha;
   pose proof (Z.abs_le (op x y)) as Hle;
   unfold JitBytecode.JitBytecode.fix_min, JitBytecode.JitBytecode.fix_max in *; lia.
Qed.

Lemma small_add_abs : forall a b, (Z.abs a < 1000000000)%Z -> (Z.abs b < 1000000000)%Z ->
 (Z.abs (a + b) < 2000000000)%Z.
Proof.
 intros a b Ha Hb. pose proof (Z.abs_triangle a b) as Ht. lia.
Qed.

Lemma small_sub_abs : forall a b, (Z.abs a < 1000000000)%Z -> (Z.abs b < 1000000000)%Z ->
 (Z.abs (a - b) < 2000000000)%Z.
Proof.
 intros a b Ha Hb.
 replace (a - b)%Z with (a + (- b))%Z by lia.
 pose proof (Z.abs_triangle a (- b)) as Ht. rewrite Z.abs_opp in Ht. lia.
Qed.

(* A source call of + on two numerals, + being PAdd in this store, reaches the sum in
   silent steps. The target numeral takes one step to the same value. *)
Lemma srun_fold_add : forall sealed rho K s x y,
 lookup F.plus_name (gfuns s) = Some (FPrim PAdd) ->
 F.small x = true -> F.small y = true ->
 K.srun sealed
   (Cfg (Eval rho (ECall F.plus_name [ENum (NInt x); ENum (NInt y)])) K s) []
   (Cfg (Ret (VNum (NInt (x + y)))) K s).
Proof.
 intros sealed rho K s x y Hlu Hx Hy.
 eapply JitKRefBase.JitKRefBase.srun_tau; [cbn; reflexivity|].
 eapply JitKRefBase.JitKRefBase.srun_tau; [cbn; reflexivity|].
 eapply JitKRefBase.JitKRefBase.srun_tau; [cbn; reflexivity|].
 eapply JitKRefBase.JitKRefBase.srun_tau; [cbn; reflexivity|].
 eapply JitKRefBase.JitKRefBase.srun_tau.
 - unfold KLPort.KLPort.next_r. cbn.
   unfold KLPort.KLPort.ret_move_r, KLPort.KLPort.call_named_r.
   unfold F.plus_name, kw in Hlu. cbn in Hlu. rewrite Hlu.
   cbn [arity_mismatch prim_arity Nat.ltb Nat.eqb firstn skipn length].
   unfold KLPort.KLPort.prim_move_r, KLPort.KLPort.prim_rule_r, KLPort.KLPort.rule_arith_r.
   rewrite (small_op_in_range sealed Z.add x y small_add_abs Hx Hy).
   cbn. reflexivity.
 - apply (JitKRefBase.JitKRefBase.srun_refl sealed).
Qed.

Theorem kref_fold_add : forall sealed D g x y,
 K.D_wf sealed D -> In (F.plus_name, FPrim PAdd) D ->
 F.small x = true -> F.small y = true ->
 K.KRef sealed D g (ECall F.plus_name [ENum (NInt x); ENum (NInt y)]) (ENum (NInt (x + y))).
Proof.
 intros sealed D g x y Dw Hin Hx Hy k w rho0 rho Ww HE.
 apply (proj2 (JitKRefBase.JitKRefBase.ERel_iff sealed D k w rho0
   (ECall F.plus_name [ENum (NInt x); ENum (NInt y)]) rho (ENum (NInt (x + y))))).
 intros j Lj w' We K0 Kt HK s0 st HS.
 destruct j as [|j].
 - apply (JitKRefBase.JitKRefBase.ObsT_0 sealed).
 - apply (JitKRefBase.JitKRefBase.ObsT_running sealed j w'
     (Cfg (Eval rho0 (ECall F.plus_name [ENum (NInt x); ENum (NInt y)])) K0 s0)
     (Cfg (Eval rho (ENum (NInt (x + y)))) Kt st)).
   + reflexivity.
   + cbn. exact I.
   + intros ex. cbn [kont mem].
     eapply JitKRefBase.JitKRefBase.KRel_throw.
     * eapply JitKRefBase.JitKRefBase.KRel_down; [|exact HK]. lia.
     * eapply JitKRefBase.JitKRefBase.SRel_down; [|exact HS]. lia.
   + intros c1 Hn.
     cbn in Hn. injection Hn as <-.
     pose proof HS as HS0.
     destruct HS0 as [_ [Has0 _]].
     eexists. split.
     * apply (srun_fold_add sealed rho0 K0 s0 x y (Has0 _ _ Hin) Hx Hy).
     * eapply JitKRefBase.JitKRefBase.KRel_ret.
       -- eapply JitKRefBase.JitKRefBase.KRel_down; [|exact HK]. lia.
       -- apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D j w'
            (ENum (NInt (x + y))) (VNum (NInt (x + y))) eq_refl).
       -- eapply JitKRefBase.JitKRefBase.SRel_down; [|exact HS]. lia.
   + intros q kk r Hio. cbn in Hio. discriminate Hio.
Qed.

Lemma srun_fold_sub : forall sealed rho K s x y,
 lookup F.minus_name (gfuns s) = Some (FPrim PSub) ->
 F.small x = true -> F.small y = true ->
 K.srun sealed
   (Cfg (Eval rho (ECall F.minus_name [ENum (NInt x); ENum (NInt y)])) K s) []
   (Cfg (Ret (VNum (NInt (x - y)))) K s).
Proof.
 intros sealed rho K s x y Hlu Hx Hy.
 eapply JitKRefBase.JitKRefBase.srun_tau; [cbn; reflexivity|].
 eapply JitKRefBase.JitKRefBase.srun_tau; [cbn; reflexivity|].
 eapply JitKRefBase.JitKRefBase.srun_tau; [cbn; reflexivity|].
 eapply JitKRefBase.JitKRefBase.srun_tau; [cbn; reflexivity|].
 eapply JitKRefBase.JitKRefBase.srun_tau.
 - unfold KLPort.KLPort.next_r. cbn.
   unfold KLPort.KLPort.ret_move_r, KLPort.KLPort.call_named_r.
   unfold F.minus_name, kw in Hlu. cbn in Hlu. rewrite Hlu.
   cbn [arity_mismatch prim_arity Nat.ltb Nat.eqb firstn skipn length].
   unfold KLPort.KLPort.prim_move_r, KLPort.KLPort.prim_rule_r, KLPort.KLPort.rule_arith_r.
   rewrite (small_op_in_range sealed Z.sub x y small_sub_abs Hx Hy).
   cbn. reflexivity.
 - apply (JitKRefBase.JitKRefBase.srun_refl sealed).
Qed.

Theorem kref_fold_sub : forall sealed D g x y,
 K.D_wf sealed D -> In (F.minus_name, FPrim PSub) D ->
 F.small x = true -> F.small y = true ->
 K.KRef sealed D g (ECall F.minus_name [ENum (NInt x); ENum (NInt y)]) (ENum (NInt (x - y))).
Proof.
 intros sealed D g x y Dw Hin Hx Hy k w rho0 rho Ww HE.
 apply (proj2 (JitKRefBase.JitKRefBase.ERel_iff sealed D k w rho0
   (ECall F.minus_name [ENum (NInt x); ENum (NInt y)]) rho (ENum (NInt (x - y))))).
 intros j Lj w' We K0 Kt HK s0 st HS.
 destruct j as [|j].
 - apply (JitKRefBase.JitKRefBase.ObsT_0 sealed).
 - apply (JitKRefBase.JitKRefBase.ObsT_running sealed j w'
     (Cfg (Eval rho0 (ECall F.minus_name [ENum (NInt x); ENum (NInt y)])) K0 s0)
     (Cfg (Eval rho (ENum (NInt (x - y)))) Kt st)).
   + reflexivity.
   + cbn. exact I.
   + intros ex. cbn [kont mem].
     eapply JitKRefBase.JitKRefBase.KRel_throw.
     * eapply JitKRefBase.JitKRefBase.KRel_down; [|exact HK]. lia.
     * eapply JitKRefBase.JitKRefBase.SRel_down; [|exact HS]. lia.
   + intros c1 Hn.
     cbn in Hn. injection Hn as <-.
     pose proof HS as HS0.
     destruct HS0 as [_ [Has0 _]].
     eexists. split.
     * apply (srun_fold_sub sealed rho0 K0 s0 x y (Has0 _ _ Hin) Hx Hy).
     * eapply JitKRefBase.JitKRefBase.KRel_ret.
       -- eapply JitKRefBase.JitKRefBase.KRel_down; [|exact HK]. lia.
       -- apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D j w'
            (ENum (NInt (x - y))) (VNum (NInt (x - y))) eq_refl).
       -- eapply JitKRefBase.JitKRefBase.SRel_down; [|exact HS]. lia.
   + intros q kk r Hio. cbn in Hio. discriminate Hio.
Qed.

(* Thaw on the source only: (freeze e) applied to no arguments steps to e in the
   identity-extended environment, allocating one cell the target does not have. *)
Lemma ERel_anti_app_frz : forall sealed D k w b rho0 rho e,
 (forall l, K.ERel sealed D k w ((id_key, VVec l) :: rho0) b rho e) ->
 K.ERel sealed D k w rho0 (EApp (EFreeze b) []) rho e.
Proof.
 intros sealed D k w b rho0 rho e He.
 apply (JitKRefBase.JitKRefBase.ERel_anti sealed D).
 intros j w' K0 s0 s Lj W HS.
 exists ((id_key, VVec (List.length (heap s0))) :: rho0), b, (with_cell s0).
 split; [|split].
 - eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|].
   eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|].
   eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|].
   apply (JitKRefBase.JitKRefBase.srun_refl sealed).
 - apply (JitKRefBase.JitKRefBase.SRel_with_cell sealed D j w' s0 s HS).
 - eapply JitKRefBase.JitKRefBase.ERel_mono; [exact Lj|exact W|apply He].
Qed.

Lemma text_eqb_sym : forall a b, text_eqb a b = text_eqb b a.
Proof.
 induction a as [|n a IH]; intros [|m b]; cbn; try reflexivity.
 rewrite N.eqb_sym, IH. reflexivity.
Qed.

Lemma envrel_cons_unread : forall sealed D k w g x v rho0 rho,
 bound g x = false ->
 K.EnvRel_with (K.VRel sealed D k) w g rho0 rho ->
 K.EnvRel_with (K.VRel sealed D k) w g ((x, v) :: rho0) rho.
Proof.
 intros sealed D k w g x v rho0 rho Hb HE y Iy.
 destruct (HE y Iy) as (v0 & v1 & E0 & E1 & HV).
 exists v0, v1. split; [|split; [exact E1|exact HV]].
 cbn. destruct (text_eqb x y) eqn:Eq.
 - apply text_eqb_eq in Eq. subst y. unfold bound in Hb.
   assert (existsb (text_eqb x) g = true) as Et.
   { apply (proj2 (existsb_exists (text_eqb x) g)). exists x. split; [exact Iy|apply text_eqb_refl]. }
   rewrite Et in Hb. discriminate Hb.
 - rewrite (text_eqb_sym x y) in Eq. rewrite Eq. exact E0.
Qed.

Theorem kref_frozen : forall sealed D g e,
 K.D_wf sealed D -> K.scoped g e = true -> bound g id_key = false ->
 bound (K.fv e) id_key = false ->
 K.KRef sealed D g (EApp (EFreeze e) []) e.
Proof.
 intros sealed D g e Dw Hs Hg Hf k w rho0 rho Ww HE.
 apply (ERel_anti_app_frz sealed D k w e rho0 rho e).
 intros l.
 eapply JitKRefBase.JitKRefBase.ERel_down; [apply le_n|].
 apply (JitKRefFund.JitKRefFund.KRef_refl sealed D g e Dw Hs k w ((id_key, VVec l) :: rho0) rho Ww).
 apply envrel_cons_unread; assumption.
Qed.

Theorem kref_do_second : forall sealed D g z c v1 v2,
 K.D_wf sealed D -> v1 <> v2 ->
 In (JitNorm.JitNorm.do_name, FUser [v1; v2] (EVar v2)) D ->
 K.KRef sealed D g (ECall JitNorm.JitNorm.do_name [ENum (NInt z); ENum (NInt c)]) (ENum (NInt c)).
Proof.
 intros sealed D g z c v1 v2 Dw Hne Hin k w rho0 rho Ww HE.
 eapply (JitKRefBase.JitKRefBase.ERel_anti_call sealed D k w _ [v1; v2] (EVar v2)
   [ENum (NInt z); ENum (NInt c)] [VNum (NInt z); VNum (NInt c)] rho0 rho (ENum (NInt c)) Hin).
 - repeat constructor; reflexivity.
 - reflexivity.
 - eapply JitKRefCompatCtl.JitKRefCompatCtl.ERel_sval.
   + cbn. destruct (text_eqb v2 v1) eqn:Eq.
     * apply text_eqb_eq in Eq. symmetry in Eq. contradiction.
     * rewrite text_eqb_refl. reflexivity.
   + reflexivity.
   + apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D k w (ENum (NInt c)) (VNum (NInt c)) eq_refl).
Qed.

Theorem kref_let_discard : forall sealed D g x z c,
 K.D_wf sealed D ->
 K.KRef sealed D g (ELet x (ENum (NInt z)) (ENum (NInt c))) (ENum (NInt c)).
Proof.
 intros sealed D g x z c Dw k w rho0 rho Ww HE.
 eapply (JitKRefBase.JitKRefBase.ERel_anti_let sealed D k w x (ENum (NInt z)) (ENum (NInt c))
   (VNum (NInt z)) rho0 rho (ENum (NInt c))).
 - reflexivity.
 - eapply JitKRefCompatCtl.JitKRefCompatCtl.ERel_sval; try reflexivity.
   apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D k w (ENum (NInt c)) (VNum (NInt c)) eq_refl).
Qed.

(* A do-frame that already holds its first argument returns whatever value it is given:
   kernel do's body is its second parameter. One target frame, no source frame. *)
Lemma KRel_do_tail : forall sealed D k w K0 K f v1 v2 vz rho,
 v1 <> v2 -> In (f, FUser [v1; v2] (EVar v2)) D ->
 K.KRel sealed D k w K0 K ->
 K.KRel sealed D k w K0 (KCallArgs f [vz] [] rho :: K).
Proof.
 intros sealed D k w K0 K f v1 v2 vz rho Hne Hin HK.
 apply (proj2 (JitKRefBase.JitKRefBase.KRel_iff sealed D k w K0 (KCallArgs f [vz] [] rho :: K))).
 intros j Lj w' We. split.
 - intros v0 v s0 s HV HS.
   destruct j as [|j]; [apply (JitKRefBase.JitKRefBase.ObsT_0 sealed)|].
   apply (JitKRefBase.JitKRefBase.ObsT_running sealed j w'
     (Cfg (Ret v0) K0 s0) (Cfg (Ret v) (KCallArgs f [vz] [] rho :: K) s)).
   + reflexivity.
   + destruct HS as (_ & _ & Has & _).
     unfold JitKRefBase.nonterm. unfold KLPort.KLPort.next_r. cbn.
     unfold KLPort.KLPort.ret_move_r. cbn.
     rewrite (JitKRefBase.call_named_user sealed f [v1; v2] (EVar v2)
       [vz; v] K s (Has _ _ Hin) eq_refl). exact I.
   + intros x. cbn [kont mem].
     destruct j as [|j']; [apply (JitKRefBase.JitKRefBase.ObsT_0 sealed)|].
     apply (JitKRefBase.JitKRefBase.ObsT_step sealed j' w' (Cfg (Throw x) K0 s0)
       (Cfg (Throw x) (KCallArgs f [vz] [] rho :: K) s)).
     * unfold JitKRefBase.nonterm. rewrite (JitKRefBase.throw_frame_next sealed (KCallArgs f [vz] [] rho) x K s eq_refl). exact I.
     * intros l c1 St. destruct (JitKRefBase.step_r_cases sealed _ _ _ St) as [[E El]|[(q & kk & r & E & _)|(r & y & Rc & _)]].
       -- rewrite (JitKRefBase.throw_frame_next sealed (KCallArgs f [vz] [] rho) x K s eq_refl) in E. injection E as <-. subst l.
          cbn [Observation.Observation.trace_of].
          eapply JitKRefBase.JitKRefBase.KRel_throw.
          ++ apply (JitKRefBase.JitKRefBase.KRel_mono sealed D k j' w w' K0 K ltac:(lia) We HK).
          ++ eapply JitKRefBase.JitKRefBase.SRel_down; [|exact HS]. lia.
       -- rewrite (JitKRefBase.throw_frame_next sealed (KCallArgs f [vz] [] rho) x K s eq_refl) in E. discriminate.
       -- cbn in Rc. discriminate.
   + intros c1 Hn.
     pose proof HS as HS0.
     destruct HS as (_ & _ & Has & _).
     unfold KLPort.KLPort.next_r in Hn. cbn in Hn.
     unfold KLPort.KLPort.ret_move_r in Hn. cbn in Hn.
     rewrite (JitKRefBase.call_named_user sealed f [v1; v2] (EVar v2)
       [vz; v] K s (Has _ _ Hin) eq_refl) in Hn. injection Hn as <-.
     eexists. split; [apply (JitKRefBase.JitKRefBase.srun_refl sealed)|].
     destruct j as [|j']; [apply (JitKRefBase.JitKRefBase.ObsT_0 sealed)|].
     apply (JitKRefBase.JitKRefBase.ObsT_running sealed j' w'
       (Cfg (Ret v0) K0 s0)
       (Cfg (Eval (combine [v1; v2] [vz; v]) (EVar v2)) K s)).
     * reflexivity.
     * unfold JitKRefBase.nonterm. cbn.
       destruct (text_eqb v2 v1) eqn:Eq; [apply text_eqb_eq in Eq; symmetry in Eq; contradiction|].
       cbn. exact I.
     * intros x. cbn [kont mem]. eapply JitKRefBase.JitKRefBase.KRel_throw.
       -- apply (JitKRefBase.JitKRefBase.KRel_mono sealed D k j' w w' K0 K ltac:(lia) We HK).
       -- eapply JitKRefBase.JitKRefBase.SRel_down; [|exact HS0]. lia.
     * intros c2 H2. cbn in H2.
       destruct (text_eqb v2 v1) eqn:Eq; [apply text_eqb_eq in Eq; symmetry in Eq; contradiction|].
       cbn in H2. rewrite text_eqb_refl in H2. injection H2 as <-.
       eexists. split; [apply (JitKRefBase.JitKRefBase.srun_refl sealed)|].
       eapply JitKRefBase.JitKRefBase.KRel_ret.
       -- apply (JitKRefBase.JitKRefBase.KRel_mono sealed D k j' w w' K0 K ltac:(lia) We HK).
       -- apply (JitKRefBase.JitKRefBase.VRel_down sealed D (S (S j')) j' w' v0 v ltac:(lia) HV).
       -- eapply JitKRefBase.JitKRefBase.SRel_down; [|exact HS0]. lia.
     * intros q kk r Hio2. cbn in Hio2.
       destruct (text_eqb v2 v1); rewrite ?text_eqb_refl in Hio2; discriminate.
   + intros q kk r Hio.
     destruct HS as (_ & _ & Has & _).
     unfold KLPort.KLPort.next_r in Hio. cbn in Hio.
     unfold KLPort.KLPort.ret_move_r in Hio. cbn in Hio.
     rewrite (JitKRefBase.call_named_user sealed f [v1; v2] (EVar v2)
       [vz; v] K s (Has _ _ Hin) eq_refl) in Hio. discriminate.
 - intros x s0 s HS.
   (* A throw already sitting on the do frame steps to the outer continuation, which the
      source continuation matches. KRel_throw_frame needs a frame on the source side too,
      and this source has none, so the step is taken by hand. *)
   destruct j as [|j]; [apply (JitKRefBase.JitKRefBase.ObsT_0 sealed)|].
   apply (JitKRefBase.JitKRefBase.ObsT_step sealed j w' (Cfg (Throw x) K0 s0)
     (Cfg (Throw x) (KCallArgs f [vz] [] rho :: K) s)).
   + unfold JitKRefBase.nonterm. rewrite (JitKRefBase.throw_frame_next sealed (KCallArgs f [vz] [] rho) x K s eq_refl). exact I.
   + intros l c1 St. destruct (JitKRefBase.step_r_cases sealed _ _ _ St) as [[E El]|[(q & kk & r & E & _)|(r & y & Rc & _)]].
     * rewrite (JitKRefBase.throw_frame_next sealed (KCallArgs f [vz] [] rho) x K s eq_refl) in E. injection E as <-.
       subst l. cbn [Observation.Observation.trace_of].
       eapply JitKRefBase.JitKRefBase.KRel_throw.
       -- apply (JitKRefBase.JitKRefBase.KRel_mono sealed D k j w w' K0 K ltac:(lia) We HK).
       -- eapply JitKRefBase.JitKRefBase.SRel_down; [|exact HS]. lia.
     * rewrite (JitKRefBase.throw_frame_next sealed (KCallArgs f [vz] [] rho) x K s eq_refl) in E. discriminate.
     * cbn in Rc. discriminate.
Qed.

Theorem kref_let_do_lits : forall sealed D g x z c v1 v2,
 K.D_wf sealed D -> v1 <> v2 ->
 In (JitNorm.JitNorm.do_name, FUser [v1; v2] (EVar v2)) D ->
 K.KRef sealed D g (ELet x (ENum (NInt z)) (ENum (NInt c)))
   (ECall JitNorm.JitNorm.do_name [ENum (NInt z); ENum (NInt c)]).
Proof.
 intros sealed D g x z c v1 v2 Dw Hne Hin k w rho0 rho Ww HE.
 eapply (JitKRefBase.JitKRefBase.ERel_push sealed D k w rho0
   (ELet x (ENum (NInt z)) (ENum (NInt c))) rho
   (ECall JitNorm.JitNorm.do_name [ENum (NInt z); ENum (NInt c)])
   rho0 (ENum (NInt z)) rho (ENum (NInt z))
   (fun K0 => KLet x (ENum (NInt c)) rho0 :: K0)
   (fun K => KCallArgs JitNorm.JitNorm.do_name [] [ENum (NInt c)] rho :: K)).
 - intros. reflexivity.
 - intros. reflexivity.
 - intros j w' K0 Kt Lj We HK.
   eapply JitKRefBase.JitKRefBase.ret_frame_tau; [exact HK|reflexivity|reflexivity| |].
   + intros j' w'' v0 v s0 s c1 Lj' We' HV HS Hn.
     cbn in Hn. injection Hn as <-.
     eexists. split.
     * eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|apply (JitKRefBase.JitKRefBase.srun_refl sealed)].
     * eapply (proj1 (JitKRefBase.JitKRefBase.ERel_iff sealed D j' w''
         ((x, v0) :: rho0) (ENum (NInt c)) rho (ENum (NInt c)))).
       -- eapply JitKRefCompatCtl.JitKRefCompatCtl.ERel_sval; try reflexivity.
          apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D j' w'' (ENum (NInt c)) (VNum (NInt c)) eq_refl).
       -- lia.
       -- eapply JitKRefBase.JitKRefBase.wext_self; exact HS.
       -- apply (KRel_do_tail sealed D j' w'' K0 Kt JitNorm.JitNorm.do_name v1 v2 v rho Hne Hin).
          apply (JitKRefBase.JitKRefBase.KRel_mono sealed D j j' w' w'' K0 Kt ltac:(lia) We' HK).
       -- apply (JitKRefBase.JitKRefBase.SRel_down sealed D (S j') j' w'' s0 s ltac:(lia) HS).
   + intros v s. eexists. cbn. reflexivity.
 - intros j w' Lj We.
   eapply JitKRefCompatCtl.JitKRefCompatCtl.ERel_sval; try reflexivity.
   apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D j w' (ENum (NInt z)) (VNum (NInt z)) eq_refl).
Qed.

(* letdo as a congruence. The binder is not in the scope, so the value it receives is unread by the
   body; kernel do then returns whatever the body returns. A numeral first argument is the
   do(2, q) case, by kref of that numeral (KRef_refl) and kref of q. *)
Theorem kref_let_do : forall sealed D g x a0 b0 a b v1 v2,
 K.D_wf sealed D -> v1 <> v2 ->
 In (JitNorm.JitNorm.do_name, FUser [v1; v2] (EVar v2)) D ->
 bound g x = false ->
 K.KRef sealed D g a0 a -> K.KRef sealed D g b0 b ->
 K.KRef sealed D g (ELet x a0 b0) (ECall JitNorm.JitNorm.do_name [a; b]).
Proof.
 intros sealed D g x a0 b0 a b v1 v2 Dw Hne Hin Hx Ha Hb k w rho0 rho Ww HE.
 eapply (JitKRefBase.JitKRefBase.ERel_push sealed D k w rho0 (ELet x a0 b0) rho
   (ECall JitNorm.JitNorm.do_name [a; b])
   rho0 a0 rho a
   (fun K0 => KLet x b0 rho0 :: K0)
   (fun K => KCallArgs JitNorm.JitNorm.do_name [] [b] rho :: K)).
 - intros. reflexivity.
 - intros. reflexivity.
 - intros j w' K0 Kt Lj We HK.
   eapply JitKRefBase.JitKRefBase.ret_frame_tau; [exact HK|reflexivity|reflexivity| |].
   + intros j' w'' v0 v s0 s c1 Lj' We' HV HS Hn.
     cbn in Hn. injection Hn as <-.
     eexists. split.
     * eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|apply (JitKRefBase.JitKRefBase.srun_refl sealed)].
     * eapply (proj1 (JitKRefBase.JitKRefBase.ERel_iff sealed D j' w''
         ((x, v0) :: rho0) b0 rho b)).
       -- apply Hb; [exact (proj2 We')|].
          apply envrel_cons_unread; [exact Hx|].
          apply (JitKRefBase.JitKRefBase.EnvRel_mono sealed D k j' w w'' g rho0 rho ltac:(lia)
            ltac:(eapply JitKRefBase.JitKRefBase.wext_trans; [exact We|exact We']) HE).
       -- lia.
       -- eapply JitKRefBase.JitKRefBase.wext_self; exact HS.
       -- apply (KRel_do_tail sealed D j' w'' K0 Kt JitNorm.JitNorm.do_name v1 v2 v rho Hne Hin).
          apply (JitKRefBase.JitKRefBase.KRel_mono sealed D j j' w' w'' K0 Kt ltac:(lia) We' HK).
       -- apply (JitKRefBase.JitKRefBase.SRel_down sealed D (S j') j' w'' s0 s ltac:(lia) HS).
   + intros v s. eexists. cbn. reflexivity.
 - intros j w' Lj We.
   apply Ha; [exact (proj2 We)|].
   apply (JitKRefBase.JitKRefBase.EnvRel_mono sealed D k j w w' g rho0 rho ltac:(lia) We HE).
Qed.

Theorem kref_let_do_num : forall sealed D g x z b0 b v1 v2,
 K.D_wf sealed D -> v1 <> v2 ->
 In (JitNorm.JitNorm.do_name, FUser [v1; v2] (EVar v2)) D ->
 bound g x = false -> K.KRef sealed D g b0 b ->
 K.KRef sealed D g (ELet x (ENum (NInt z)) b0)
   (ECall JitNorm.JitNorm.do_name [ENum (NInt z); b]).
Proof.
 intros sealed D g x z b0 b v1 v2 Dw Hne Hin Hx Hb.
 apply (kref_let_do sealed D g x (ENum (NInt z)) b0 (ENum (NInt z)) b v1 v2 Dw Hne Hin Hx).
 - apply (JitKRefFund.JitKRefFund.KRef_refl sealed D g (ENum (NInt z)) Dw). reflexivity.
 - exact Hb.
Qed.

(* One-parameter depth cut whose argument is a numeral: the region is a fresh let of the
   numeral and a parameter let of that fresh name, and the body is alpha to the callee.
   aeq_sound is the body. The argument is the numeral, by the same literal KRef as do(2, q). *)
Theorem kref_cut_one_num : forall sealed D scope g f p body eG z,
 K.D_wf sealed D -> f <> p ->
 In (g, FUser [p] eG) D ->
 K.scoped [p] body = true -> F.aeq [] body eG = true ->
 K.KRef sealed D scope
   (ELet f (ENum (NInt z)) (ELet p (EVar f) body))
   (ECall g [ENum (NInt z)]).
Proof.
 intros sealed D scope g f p body eG z Dw Hfp Hin Hs Ha k w rho0 rho Ww HE.
 eapply (JitKRefBase.JitKRefBase.ERel_push sealed D k w rho0
   (ELet f (ENum (NInt z)) (ELet p (EVar f) body)) rho
   (ECall g [ENum (NInt z)])
   rho0 (ENum (NInt z)) rho (ENum (NInt z))
   (fun K0 => KLet f (ELet p (EVar f) body) rho0 :: K0)
   (fun K => KCallArgs g [] [] rho :: K)).
 - intros. reflexivity.
 - intros. reflexivity.
 - intros j w' K0 Kt Lj We HK.
   apply (JitKRefBase.JitKRefBase.KRel_push sealed D j w'
     (KLet f (ELet p (EVar f) body) rho0) (KCallArgs g [] [] rho) K0 Kt HK eq_refl eq_refl).
   intros j' w'' v0 v s0 s Lj' We' HV HS.
   destruct j' as [|j']; [apply (JitKRefBase.JitKRefBase.ObsT_0 sealed)|].
   apply (JitKRefBase.JitKRefBase.ObsT_running sealed j' w''
     (Cfg (Ret v0) (KLet f (ELet p (EVar f) body) rho0 :: K0) s0)
     (Cfg (Ret v) (KCallArgs g [] [] rho :: Kt) s)).
   + reflexivity.
   + pose proof HS as HS0. destruct HS as (_ & _ & Has & _).
     unfold JitKRefBase.nonterm. unfold KLPort.KLPort.next_r. cbn.
     unfold KLPort.KLPort.ret_move_r. cbn.
     rewrite (JitKRefBase.call_named_user sealed g [p] eG [v] Kt s (Has _ _ Hin) eq_refl). exact I.
   + intros x. cbn [kont mem].
     apply (JitKRefBase.JitKRefBase.KRel_throw_frame sealed D j w'
       (KLet f (ELet p (EVar f) body) rho0) (KCallArgs g [] [] rho) K0 Kt HK eq_refl eq_refl
       j' w'' x s0 s ltac:(lia) We').
     apply (JitKRefBase.JitKRefBase.SRel_down sealed D (S j') j' w'' s0 s ltac:(lia) HS).
   + intros c1 Hn.
     pose proof HS as HS0. destruct HS as (_ & _ & Has & _).
     unfold KLPort.KLPort.next_r in Hn. cbn in Hn.
     unfold KLPort.KLPort.ret_move_r in Hn. cbn in Hn.
     rewrite (JitKRefBase.call_named_user sealed g [p] eG [v] Kt s (Has _ _ Hin) eq_refl) in Hn.
     injection Hn as <-.
     eexists. split.
     * eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|apply (JitKRefBase.JitKRefBase.srun_refl sealed)].
     * eapply (proj1 (JitKRefBase.JitKRefBase.ERel_iff sealed D j' w''
         ((f, v0) :: rho0) (ELet p (EVar f) body) (combine [p] [v]) eG)).
       -- apply (JitKRefBase.JitKRefBase.ERel_anti_let sealed D j' w'' p (EVar f) body v0 ((f, v0) :: rho0) (combine [p] [v]) eG).
          ++ cbn. rewrite text_eqb_refl. reflexivity.
          ++ apply (JitFrontInline.JitFrontInline.aeq_sound sealed D [p] body eG Dw Hs Ha j' w''
               ((p, v0) :: (f, v0) :: rho0) (combine [p] [v]) (proj2 We')).
             intros y Iy. destruct Iy as [->|[]].
             exists v0, v. split; [cbn; rewrite text_eqb_refl; reflexivity|].
             split; [cbn; rewrite text_eqb_refl; reflexivity|].
             apply (JitKRefBase.JitKRefBase.VRel_down sealed D (S j') j' w'' v0 v ltac:(lia) HV).
       -- lia.
       -- eapply JitKRefBase.JitKRefBase.wext_self; exact HS0.
       -- apply (JitKRefBase.JitKRefBase.KRel_mono sealed D j j' w' w'' K0 Kt ltac:(lia) We' HK).
       -- apply (JitKRefBase.JitKRefBase.SRel_down sealed D (S j') j' w'' s0 s ltac:(lia) HS0).
   + intros q kk r Hio.
     destruct HS as (_ & _ & Has & _).
     unfold KLPort.KLPort.next_r in Hio. cbn in Hio.
     unfold KLPort.KLPort.ret_move_r in Hio. cbn in Hio.
     rewrite (JitKRefBase.call_named_user sealed g [p] eG [v] Kt s (Has _ _ Hin) eq_refl) in Hio.
     discriminate.
 - intros j w' Lj We.
   eapply JitKRefCompatCtl.JitKRefCompatCtl.ERel_sval; try reflexivity.
   apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D j w' (ENum (NInt z)) (VNum (NInt z)) eq_refl).
Qed.

(* Two numerals: the second argument is evaluated under the call frame that already holds the
   first, then the callee is entered with both values. aeq_sound is the body, as in the
   one-parameter cut. *)
Theorem kref_cut_two_num : forall sealed D scope g f1 f2 p1 p2 body eG z1 z2,
 K.D_wf sealed D -> f1 <> f2 -> f2 <> p1 -> p1 <> p2 ->
 In (g, FUser [p1; p2] eG) D ->
 K.scoped [p1; p2] body = true -> F.aeq [] body eG = true ->
 K.KRef sealed D scope
   (ELet f1 (ENum (NInt z1)) (ELet f2 (ENum (NInt z2)) (ELet p1 (EVar f1) (ELet p2 (EVar f2) body))))
   (ECall g [ENum (NInt z1); ENum (NInt z2)]).
Proof.
 intros sealed D scope g f1 f2 p1 p2 body eG z1 z2 Dw Hf Hfp Hp Hin Hs Ha k w rho0 rho Ww HE.
 eapply (JitKRefBase.JitKRefBase.ERel_push sealed D k w rho0
   (ELet f1 (ENum (NInt z1)) (ELet f2 (ENum (NInt z2)) (ELet p1 (EVar f1) (ELet p2 (EVar f2) body)))) rho
   (ECall g [ENum (NInt z1); ENum (NInt z2)])
   rho0 (ENum (NInt z1)) rho (ENum (NInt z1))
   (fun K0 => KLet f1 (ELet f2 (ENum (NInt z2)) (ELet p1 (EVar f1) (ELet p2 (EVar f2) body))) rho0 :: K0)
   (fun K => KCallArgs g [] [ENum (NInt z2)] rho :: K)).
 - intros. reflexivity.
 - intros. reflexivity.
 - intros j w' K0 Kt Lj We HK.
   eapply JitKRefBase.JitKRefBase.ret_frame_tau; [exact HK|reflexivity|reflexivity| |].
   + intros j1 w1 v0 v s0 s c1 Lj1 We1 HV HS Hn.
     cbn in Hn. injection Hn as <-.
     eexists. split.
     * eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|apply (JitKRefBase.JitKRefBase.srun_refl sealed)].
     * destruct j1 as [|j1]; [apply (JitKRefBase.JitKRefBase.ObsT_0 sealed)|].
       apply (JitKRefBase.JitKRefBase.ObsT_running sealed j1 w1
         (Cfg (Eval ((f1, v0) :: rho0) (ELet f2 (ENum (NInt z2)) (ELet p1 (EVar f1) (ELet p2 (EVar f2) body)))) K0 s0)
         (Cfg (Eval rho (ENum (NInt z2))) (KCallArgs g [v] [] rho :: Kt) s)).
       -- reflexivity.
       -- unfold JitKRefBase.nonterm. cbn. exact I.
       -- intros x. cbn [kont mem].
          destruct j1 as [|j2]; [apply (JitKRefBase.JitKRefBase.ObsT_0 sealed)|].
          apply (JitKRefBase.JitKRefBase.ObsT_step sealed j2 w1
            (Cfg (Throw x) K0 s0) (Cfg (Throw x) (KCallArgs g [v] [] rho :: Kt) s)).
          ++ unfold JitKRefBase.nonterm.
             rewrite (JitKRefBase.throw_frame_next sealed (KCallArgs g [v] [] rho) x Kt s eq_refl). exact I.
          ++ intros l cT St. destruct (JitKRefBase.step_r_cases sealed _ _ _ St) as [[E El]|[(q & kk & r & E & _)|(r & y & Rc & _)]].
             ** rewrite (JitKRefBase.throw_frame_next sealed (KCallArgs g [v] [] rho) x Kt s eq_refl) in E.
                injection E as <-. subst l. cbn [Observation.Observation.trace_of].
                eapply JitKRefBase.JitKRefBase.KRel_throw.
                --- apply (JitKRefBase.JitKRefBase.KRel_mono sealed D j j2 w' w1 K0 Kt ltac:(lia) We1 HK).
                --- apply (JitKRefBase.JitKRefBase.SRel_down sealed D (S (S (S j2))) j2 w1 s0 s ltac:(lia) HS).
             ** rewrite (JitKRefBase.throw_frame_next sealed (KCallArgs g [v] [] rho) x Kt s eq_refl) in E. discriminate.
             ** cbn in Rc. discriminate.
       -- intros c2 H2. cbn in H2. injection H2 as <-.
          eexists. split.
          ++ eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|].
             eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|apply (JitKRefBase.JitKRefBase.srun_refl sealed)].
          ++ destruct j1 as [|j2]; [apply (JitKRefBase.JitKRefBase.ObsT_0 sealed)|].
             pose proof HS as HS0. destruct HS as (_ & _ & Has & _).
             apply (JitKRefBase.JitKRefBase.ObsT_running sealed j2 w1
               (Cfg (Ret (VNum (NInt z2)))
                  (KLet f2 (ELet p1 (EVar f1) (ELet p2 (EVar f2) body)) ((f1, v0) :: rho0) :: K0) s0)
               (Cfg (Ret (VNum (NInt z2))) (KCallArgs g [v] [] rho :: Kt) s)).
             ** reflexivity.
             ** unfold JitKRefBase.nonterm. unfold KLPort.KLPort.next_r. cbn.
                unfold KLPort.KLPort.ret_move_r. cbn.
                rewrite (JitKRefBase.call_named_user sealed g [p1; p2] eG [v; VNum (NInt z2)] Kt s (Has _ _ Hin) eq_refl).
                exact I.
             ** intros x. cbn [kont mem].
                apply (JitKRefBase.JitKRefBase.KRel_throw_frame sealed D j w'
                  (KLet f2 (ELet p1 (EVar f1) (ELet p2 (EVar f2) body)) ((f1, v0) :: rho0))
                  (KCallArgs g [v] [] rho) K0 Kt HK eq_refl eq_refl j2 w1 x s0 s ltac:(lia) We1).
                apply (JitKRefBase.JitKRefBase.SRel_down sealed D (S (S (S j2))) j2 w1 s0 s ltac:(lia) HS0).
             ** intros c3 H3.
                unfold KLPort.KLPort.next_r in H3. cbn in H3.
                unfold KLPort.KLPort.ret_move_r in H3. cbn in H3.
                rewrite (JitKRefBase.call_named_user sealed g [p1; p2] eG [v; VNum (NInt z2)] Kt s (Has _ _ Hin) eq_refl) in H3.
                injection H3 as <-.
                eexists. split.
                --- eapply JitKRefBase.JitKRefBase.srun_tau; [reflexivity|apply (JitKRefBase.JitKRefBase.srun_refl sealed)].
                --- eapply (proj1 (JitKRefBase.JitKRefBase.ERel_iff sealed D j2 w1
                      ((f2, VNum (NInt z2)) :: (f1, v0) :: rho0)
                      (ELet p1 (EVar f1) (ELet p2 (EVar f2) body))
                      (combine [p1; p2] [v; VNum (NInt z2)]) eG)).
                    +++ apply (JitKRefBase.JitKRefBase.ERel_anti_let sealed D j2 w1 p1 (EVar f1)
                          (ELet p2 (EVar f2) body) v0
                          ((f2, VNum (NInt z2)) :: (f1, v0) :: rho0)
                          (combine [p1; p2] [v; VNum (NInt z2)]) eG).
                        *** cbn. destruct (text_eqb f1 f2) eqn:Eqf.
                            { apply text_eqb_eq in Eqf. contradiction. }
                            rewrite text_eqb_refl. reflexivity.
                        *** apply (JitKRefBase.JitKRefBase.ERel_anti_let sealed D j2 w1 p2 (EVar f2) body
                              (VNum (NInt z2))
                              ((p1, v0) :: (f2, VNum (NInt z2)) :: (f1, v0) :: rho0)
                              (combine [p1; p2] [v; VNum (NInt z2)]) eG).
                            ---- cbn. destruct (text_eqb f2 p1) eqn:Eq2.
                                 { apply text_eqb_eq in Eq2. contradiction. }
                                 rewrite text_eqb_refl. reflexivity.
                            ---- apply (JitFrontInline.JitFrontInline.aeq_sound sealed D [p1; p2] body eG Dw Hs Ha
                                   j2 w1
                                   ((p2, VNum (NInt z2)) :: (p1, v0) :: (f2, VNum (NInt z2)) :: (f1, v0) :: rho0)
                                   (combine [p1; p2] [v; VNum (NInt z2)]) (proj2 We1)).
                                 intros y Iy. destruct Iy as [->|[->|[]]].
                                 ++++ exists v0, v.
                                      split.
                                      **** cbn. destruct (text_eqb y p2) eqn:Eqs.
                                           { apply text_eqb_eq in Eqs. exfalso. apply Hp. exact Eqs. }
                                           rewrite text_eqb_refl. reflexivity.
                                      **** split.
                                           ***** cbn. rewrite text_eqb_refl. reflexivity.
                                           ***** apply (JitKRefBase.JitKRefBase.VRel_down sealed D (S (S (S j2))) j2 w1 v0 v ltac:(lia) HV).
                                 ++++ exists (VNum (NInt z2)), (VNum (NInt z2)).
                                      split; [cbn; rewrite text_eqb_refl; reflexivity|].
                                      split.
                                      **** cbn. destruct (text_eqb y p1) eqn:Eqt.
                                           { apply text_eqb_eq in Eqt. exfalso. apply Hp. symmetry. exact Eqt. }
                                           rewrite text_eqb_refl. reflexivity.
                                      **** apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D j2 w1
                                        (ENum (NInt z2)) (VNum (NInt z2)) eq_refl).
                    +++ lia.
                    +++ eapply JitKRefBase.JitKRefBase.wext_self; exact HS0.
                    +++ apply (JitKRefBase.JitKRefBase.KRel_mono sealed D j j2 w' w1 K0 Kt ltac:(lia) We1 HK).
                    +++ apply (JitKRefBase.JitKRefBase.SRel_down sealed D (S (S (S j2))) j2 w1 s0 s ltac:(lia) HS0).
             ** intros q kk r Hio.
                unfold KLPort.KLPort.next_r in Hio. cbn in Hio.
                unfold KLPort.KLPort.ret_move_r in Hio. cbn in Hio.
                rewrite (JitKRefBase.call_named_user sealed g [p1; p2] eG [v; VNum (NInt z2)] Kt s (Has _ _ Hin) eq_refl) in Hio.
                discriminate.
       -- intros q kk r Hio. cbn in Hio. discriminate.
   + intros v0 s0. eexists. cbn. reflexivity.
 - intros j w' Lj We.
   eapply JitKRefCompatCtl.JitKRefCompatCtl.ERel_sval; try reflexivity.
   apply (JitKRefCompatCtl.JitKRefCompatCtl.VRel_lit sealed D j w' (ENum (NInt z1)) (VNum (NInt z1)) eq_refl).
Qed.

(* inl_eq's fold row, as a boolean fact: with fold on, a source + or - accepted against
   the constant c is exactly sval of that call returning c (including the small cut
   inside sval). No KRef. *)
Lemma inl_fold_sval : forall fuel letdo D sg rn f a b c,
 (text_eqb f F.plus_name || text_eqb f F.minus_name) = true ->
 F.inl_eq (S fuel) true letdo D sg rn (ECall f [a; b]) (ENum (NInt c)) = true ->
 F.sval sg rn (ECall f [a; b]) = Some c.
Proof.
 intros fuel letdo D sg rn f a b c Hop H.
 unfold F.inl_eq in H. rewrite Hop in H.
 remember (F.sval sg rn (ECall f [a; b])) as sv eqn:Hsv in H.
 destruct sv as [c'|]; [|discriminate H].
 apply Z.eqb_eq in H. rewrite <- H in Hsv. symmetry. exact Hsv.
Qed.

(* inl_eq's letdo row: a source let whose binder is not free in the body, accepted
   against a binary do, splits into the two recursive checks. Boolean fact, not KRef. *)
Lemma inl_letdo_parts : forall fuel fold D sg rn x a0 b0 a b,
 negb (bound (K.fv b0) x) = true ->
 F.inl_eq (S fuel) fold true D sg rn (ELet x a0 b0) (ECall JitNorm.JitNorm.do_name [a; b]) = true ->
 F.inl_eq fuel fold true D sg rn a0 a = true /\
 F.inl_eq fuel fold true D sg rn b0 b = true.
Proof.
 intros fuel fold D sg rn x a0 b0 a b Hf H.
 unfold F.inl_eq in H. rewrite Hf in H. simpl in H.
 apply andb_prop in H. exact H.
Qed.

(* Depth cut, outside the letdo row: a source let accepted against a call whose name is
   not do is the cut conjunction. The recursive argument checks stay inside that bool. *)
Lemma inl_depth_cut_shape : forall fuel fold D sg rn x a0 b0 g l,
 text_eqb g JitNorm.JitNorm.do_name = false ->
 F.inl_eq (S fuel) fold true D sg rn (ELet x a0 b0) (ECall g l) = true ->
 exists ps eG fr rest pl body,
   lookup g D = Some (FUser ps eG) /\
   F.take_lets (List.length ps) (ELet x a0 b0) = Some (fr, rest) /\
   F.take_lets (List.length ps) rest = Some (pl, body) /\
   Nat.eqb (List.length l) (List.length ps) = true /\
   JitNormStage0.JitNormStage0.names_eqb (map fst pl) ps = true /\
   F.vars_are (map snd pl) (map fst fr) = true /\
   F.fresh_seq [] fr = true /\
   F.disjoint (map fst pl) (map fst fr) = true /\
   K.scoped ps body = true /\
   F.aeq [] body eG = true.
Proof.
 intros fuel fold D sg rn x a0 b0 g l Hdo H.
 unfold F.inl_eq in H.
 destruct l as [|p [|q l']]; simpl in H.
 - destruct (lookup g D) as [[|ps eG]|] eqn:HL; try discriminate H.
   destruct (F.take_lets (List.length ps) (ELet x a0 b0)) as [[fr rest]|] eqn:Ht1; try discriminate H.
   destruct (F.take_lets (List.length ps) rest) as [[pl body]|] eqn:Ht2; try discriminate H.
   repeat (apply andb_prop in H as [H ?]).
   exists ps, eG, fr, rest, pl, body. repeat split; try assumption; reflexivity.
 - destruct (lookup g D) as [[|ps eG]|] eqn:HL; try discriminate H.
   destruct (F.take_lets (List.length ps) (ELet x a0 b0)) as [[fr rest]|] eqn:Ht1; try discriminate H.
   destruct (F.take_lets (List.length ps) rest) as [[pl body]|] eqn:Ht2; try discriminate H.
   repeat (apply andb_prop in H as [H ?]).
   exists ps, eG, fr, rest, pl, body. repeat split; try assumption; reflexivity.
 - destruct l' as [|r l''].
   + rewrite Hdo in H. simpl in H.
     destruct (lookup g D) as [[|ps eG]|] eqn:HL; try discriminate H.
     destruct (F.take_lets (List.length ps) (ELet x a0 b0)) as [[fr rest]|] eqn:Ht1; try discriminate H.
     destruct (F.take_lets (List.length ps) rest) as [[pl body]|] eqn:Ht2; try discriminate H.
     repeat (apply andb_prop in H as [H ?]).
     exists ps, eG, fr, rest, pl, body. repeat split; try assumption; reflexivity.
   + destruct (lookup g D) as [[|ps eG]|] eqn:HL; try discriminate H.
     destruct (F.take_lets (List.length ps) (ELet x a0 b0)) as [[fr rest]|] eqn:Ht1; try discriminate H.
     destruct (F.take_lets (List.length ps) rest) as [[pl body]|] eqn:Ht2; try discriminate H.
     repeat (apply andb_prop in H as [H ?]).
     exists ps, eG, fr, rest, pl, body. repeat split; try assumption; reflexivity.
Qed.

(* The site form, read off JitFrontD.peel as inl_site reads it: every parameter of f is
   integer-substituted (none kept as a fresh let, none frozen), and the expansion's remaining
   body N passes chk_inline_int against f's lowered body in D. This is a checker only: its
   KRef reading is chk_inline_int_sound at the body, plus the gap below at the site. *)
Definition sg_of_sargs (sgF : list (name * F.sarg)) : option isg :=
 fold_right (fun q acc => match acc, snd q with
   | Some l, F.SInt z => Some ((fst q, z) :: l) | _, _ => None end) (Some []) sgF.

Definition chk_inline_int_site (D : list (name * fundef)) (f : name) (nargs : list expr) (e : expr) : bool :=
 match lookup f D with
 | Some (FUser ps eF) =>
   match F.peel ps nargs e with
   | Some (sgF, [], r) =>
     match sg_of_sargs sgF, F.peel_params [] r with
     | Some sg, Some N => chk_inline_int sg [] eF N
     | _, _ => false end
   | _ => false end
 | _ => false end.

(* ======================= the one gap ======================= *)
(* GAP: lets_int sg e0 refines to subst_int sg e0 (literal substitution under closures; no file proves it). *)
Lemma subst_int_lets_gap : forall sealed D, K.D_wf sealed D ->
 forall sg g e0, nodupb (dom sg) = true -> F.disjoint (dom sg) g = true ->
 K.scoped (dom sg ++ g) e0 = true -> K.KRef sealed D g (lets_int sg e0) (subst_int sg e0).
Proof. Admitted.

(* ======================= pins (tests, not evidence) ======================= *)
Definition xv : name := kw "x".
Definition yv : name := kw "y".
Definition fv : name := kw "f".
Definition sg42 : isg := [(xv, 42%Z)].

Example subst_int_var : subst_int sg42 (EVar xv) = ENum (NInt 42).
Proof. reflexivity. Qed.
Example subst_int_other : subst_int sg42 (EVar yv) = EVar yv.
Proof. reflexivity. Qed.
Example subst_int_shadow : subst_int sg42 (ELam xv (EVar xv)) = ELam xv (EVar xv).
Proof. reflexivity. Qed.
(* Under a freeze, id_key is the closure's identity cell, not a parameter: no substitution. *)
Example subst_int_freeze_id : subst_int [(id_key, 42%Z)] (EFreeze (EVar id_key)) = EFreeze (EVar id_key).
Proof. reflexivity. Qed.
Example subst_int_lets : lets_int sg42 (EVar xv) = ELet xv (ENum (NInt 42)) (EVar xv).
Proof. reflexivity. Qed.

Example chk_inline_int_accepts : chk_inline_int sg42 [] (EVar xv) (ENum (NInt 42)) = true.
Proof. vm_compute. reflexivity. Qed.
Example chk_inline_int_rejects_wrong : chk_inline_int sg42 [] (EVar xv) (ENum (NInt 43)) = false.
Proof. vm_compute. reflexivity. Qed.
(* A frozen argument's shape: the source thaws the parameter, the target is the bare term.
   subst_int leaves the application of the variable in place, so aeq rejects it. *)
Example chk_inline_int_rejects_thaw : chk_inline_int sg42 [] (EApp (EVar xv) []) (EVar yv) = false.
Proof. vm_compute. reflexivity. Qed.

Definition D_site : list (name * fundef) := [(fv, FUser [xv] (EVar xv))].
Example chk_inline_int_site_accepts :
 chk_inline_int_site D_site fv [ENum (NInt 42)] (ENum (NInt 42)) = true.
Proof. vm_compute. reflexivity. Qed.
Example chk_inline_int_site_rejects_frozen :
 chk_inline_int_site D_site fv [EFreeze (EVar yv)] (EVar yv) = false.
Proof. vm_compute. reflexivity. Qed.

End JitFrontInlineInt.
