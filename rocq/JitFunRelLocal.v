(* FunRel quantifies over every binding in the store, so one uninstalled name blocks
   validation of every definition. The restriction below keeps a chosen name set and every
   primitive binding, drops the other bytecode closures, and restores FunRel. A source run
   whose evaluated expressions and callee bodies only call names in that set (and never
   apply a computed value, trap-error, or eval-kl) agrees with the same control on the
   unrestricted store. *)
From Stdlib Require Import List ZArith NArith PArith Bool PeanoNat Lia.
From Buri Require Import Observation KLSyntax KLValue KLSemantics KLPort JitFloat JitBytecode JitMeta JitProfile JitLowerRel JitLowerKont JitLowerStable JitLowerPrim JitLowerStep JitLowerThm.
Import ListNotations.
Module JitFunRelLocal.
Import Observation.Observation KLSyntax.KLSyntax KLValue.KLValue KLSemantics.KLSemantics KLPort.KLPort
 JitProfile.JitProfile JitLowerRel.JitLowerRel JitLowerKont.JitLowerKont JitLowerStable.JitLowerStable JitLowerPrim.JitLowerPrim JitLowerStep.JitLowerStep JitLowerThm.JitLowerThm.
Module B := JitBytecode.JitBytecode.

Definition keep_name (ns : list name) (f : name) : bool :=
  match prim_of_name f with Some _ => true | None => existsb (text_eqb f) ns end.

Definition restrict_gfuns (ns : list name) (g : list (name * fundef)) : list (name * fundef) :=
  filter (fun p => keep_name ns (fst p)) g.

Definition restrict_store (ns : list name) (s : store) : store :=
  Store (heap s) (gvals s) (restrict_gfuns ns (gfuns s)).

Lemma keep_prim : forall ns f p, prim_of_name f = Some p -> keep_name ns f = true.
Proof. intros ns f p H. unfold keep_name. rewrite H. reflexivity. Qed.

Lemma keep_in_ns : forall ns f, In f ns -> keep_name ns f = true.
Proof.
  intros ns f Hin. unfold keep_name. destruct (prim_of_name f); [reflexivity|].
  apply existsb_exists. exists f. split; [exact Hin|apply text_eqb_refl].
Qed.

Lemma existsb_text_in : forall f ns, existsb (text_eqb f) ns = true -> In f ns.
Proof.
  intros f ns H. apply existsb_exists in H. destruct H as [y [Hin Heq]].
  apply text_eqb_eq in Heq. subst y. exact Hin.
Qed.

Lemma keep_user_in : forall ns f, keep_name ns f = true -> prim_of_name f = None -> In f ns.
Proof.
  intros ns f Hk Hn. unfold keep_name in Hk. rewrite Hn in Hk. apply existsb_text_in. exact Hk.
Qed.

Lemma lookup_filter_keep : forall ns f (g : list (name * fundef)),
  lookup f (filter (fun p => keep_name ns (fst p)) g) =
  if keep_name ns f then lookup f g else None.
Proof.
  intros ns f g. induction g as [|[y d] g IH]; cbn.
  - destruct (keep_name ns f); reflexivity.
  - destruct (keep_name ns y) eqn:Ky; cbn.
    + destruct (text_eqb f y) eqn:E.
      * apply text_eqb_eq in E. subst y. rewrite Ky. reflexivity.
      * rewrite IH. destruct (keep_name ns f); reflexivity.
    + destruct (text_eqb f y) eqn:E.
      * apply text_eqb_eq in E. subst y. rewrite Ky. rewrite IH. rewrite Ky. reflexivity.
      * rewrite IH. reflexivity.
Qed.

Lemma lookup_restrict : forall ns s f,
  lookup f (gfuns (restrict_store ns s)) = if keep_name ns f then lookup f (gfuns s) else None.
Proof. intros. unfold restrict_store, restrict_gfuns. cbn. apply lookup_filter_keep. Qed.

Lemma lookup_restrict_some : forall ns s f d,
  lookup f (gfuns (restrict_store ns s)) = Some d ->
  keep_name ns f = true /\ lookup f (gfuns s) = Some d.
Proof.
  intros ns s f d H. rewrite lookup_restrict in H.
  destruct (keep_name ns f); [split; auto|discriminate].
Qed.

Lemma lookup_in_fst : forall A (f : name) (l : list (name * A)) d,
  lookup f l = Some d -> In f (map fst l).
Proof.
  intros A f l. induction l as [|[y v] l IH]; intros d H; cbn in *.
  - discriminate.
  - destruct (text_eqb f y) eqn:E.
    + apply text_eqb_eq in E. subst y. left. reflexivity.
    + right. eapply IH. exact H.
Qed.

Lemma in_fst_lookup : forall A (f : name) (l : list (name * A)),
  In f (map fst l) -> exists d, lookup f l = Some d.
Proof.
  intros A f l. induction l as [|[y v] l IH]; intros H; cbn in *.
  - contradiction.
  - destruct H as [Eq|H].
    + subst y. rewrite text_eqb_refl. exists v. reflexivity.
    + destruct (text_eqb f y) eqn:E.
      * exists v. reflexivity.
      * apply IH. exact H.
Qed.

Fixpoint tfilter {A} (keep : positive -> bool) (m : B.tree A) : B.tree A :=
  match m with
  | B.Leaf => B.Leaf
  | B.Node l v r =>
      B.Node (tfilter (fun k => keep (xO k)) l)
             (match v with Some x => if keep xH then Some x else None | None => None end)
             (tfilter (fun k => keep (xI k)) r)
  end.

Lemma tfilter_get : forall A (keep : positive -> bool) (k : positive) (m : B.tree A),
  B.tget k (tfilter keep m) =
  match B.tget k m with Some x => if keep k then Some x else None | None => None end.
Proof.
  intros A keep k. revert keep. induction k as [k IH|k IH|]; intros keep [|l v r]; cbn.
  - reflexivity.
  - rewrite IH. reflexivity.
  - reflexivity.
  - rewrite IH. reflexivity.
  - reflexivity.
  - destruct v as [x|]; [|reflexivity]. destruct (keep xH); reflexivity.
Qed.

Definition sym_kept (ns : list name) (s : store) (p : positive) : bool :=
  existsb (fun nm => Pos.eqb (B.sym_of_text nm) p) (map fst (gfuns (restrict_store ns s))).

Lemma sym_kept_lookup : forall ns s f d,
  lookup f (gfuns (restrict_store ns s)) = Some d ->
  sym_kept ns s (B.sym_of_text f) = true.
Proof.
  intros ns s f d H. unfold sym_kept. apply existsb_exists. exists f.
  split; [eapply lookup_in_fst; exact H|apply Pos.eqb_refl].
Qed.

Lemma sym_kept_name : forall ns s p,
  sym_kept ns s p = true ->
  exists f d, B.sym_of_text f = p /\ lookup f (gfuns (restrict_store ns s)) = Some d.
Proof.
  intros ns s p H. unfold sym_kept in H. apply existsb_exists in H.
  destruct H as [f [Hin Hb]]. apply Pos.eqb_eq in Hb.
  destruct (in_fst_lookup _ f _ Hin) as [d Hd].
  exists f, d. split; [exact Hb|exact Hd].
Qed.

Definition restrict_machine (ns : list name) (s : store) (m : B.machine) : B.machine :=
  B.set_globals m (B.m_gval m) (tfilter (sym_kept ns s) (B.m_gfun m)) (B.m_sealed m) (B.m_seal_user m).

Record prims_ok (s : store) : Prop := {
  po_name : forall f p, prim_of_name f = Some p -> lookup f (gfuns s) = Some (FPrim p);
  po_prim : forall f p, lookup f (gfuns s) = Some (FPrim p) -> prim_of_name f = Some p
}.

Definition callees_installed (ns : list name) (s : store) (m : B.machine) : Prop :=
  forall f ps b, In f ns -> lookup f (gfuns s) = Some (FUser ps b) ->
    exists l c caps, B.tget (B.sym_of_text f) (B.m_gfun m) = Some (B.VClo l) /\
      B.tget l (B.m_heap m) = Some (B.OClo c caps) /\
      B.code_arity c = N.of_nat (length ps) /\ B.code_entry c = None /\ CompFn c ps b.

Lemma fuser_in_ns : forall ns s f ps b,
  prims_ok s ->
  lookup f (gfuns (restrict_store ns s)) = Some (FUser ps b) ->
  In f ns /\ lookup f (gfuns s) = Some (FUser ps b).
Proof.
  intros ns s f ps b Hp Hl.
  destruct (lookup_restrict_some _ _ _ _ Hl) as [Hk Hs].
  destruct (prim_of_name f) as [p|] eqn:Pn.
  - exfalso. rewrite (po_name _ Hp _ _ Pn) in Hs. discriminate.
  - split; [apply keep_user_in; assumption|exact Hs].
Qed.

Lemma FunRel_of_callees : forall ns s m,
  prims_ok s -> callees_installed ns s m -> FunRel (restrict_store ns s) (restrict_machine ns s m).
Proof.
  intros ns s m Hp Hc. constructor.
  - intros f ps b Hl.
    destruct (fuser_in_ns _ _ _ _ _ Hp Hl) as [Hin Hs].
    destruct (Hc f ps b Hin Hs) as (l & c & caps & Hg & Hh & Ha & He & Hfn).
    exists l, c, caps. unfold restrict_machine. cbn.
    rewrite tfilter_get. rewrite Hg. rewrite (sym_kept_lookup _ _ _ _ Hl).
    split; [reflexivity|]. rewrite Hh. repeat split; assumption.
  - intros f Hl l Hv. unfold restrict_machine in Hv. cbn in Hv. rewrite tfilter_get in Hv.
    destruct (B.tget (B.sym_of_text f) (B.m_gfun m)) as [v|]; cbn in Hv.
    + destruct (sym_kept ns s (B.sym_of_text f)) eqn:Sk; cbn in Hv; [|discriminate].
      destruct (sym_kept_name _ _ _ Sk) as (f' & d & Heq & Hlook).
      apply B.sym_of_text_inj in Heq. subst f'. rewrite Hlook in Hl. discriminate.
    + discriminate.
  - intros f p Hl.
    destruct (lookup_restrict_some _ _ _ _ Hl) as [_ Hs]. apply (po_prim _ Hp _ _ Hs).
  - intros f p Hpname. rewrite lookup_restrict. rewrite (keep_prim ns f p Hpname).
    apply (po_name _ Hp _ _ Hpname).
Qed.

Lemma Com_of_callees : forall ns s m,
  B.m_handlers m = [] -> prims_ok s -> callees_installed ns s m ->
  Com (restrict_store ns s) (restrict_machine ns s m).
Proof.
  intros ns s m Hh Hp Hc. split.
  - unfold restrict_machine. cbn. exact Hh.
  - apply FunRel_of_callees; assumption.
Qed.

Lemma entered_restrict : forall ns s m c args,
  entered m c args -> entered (restrict_machine ns s m) c args.
Proof.
  intros ns s m c args [Hc [Hr [Hk Ha]]]. unfold entered, restrict_machine. cbn.
  repeat split; assumption.
Qed.

Theorem call_preservation_if_callees : forall E pt sealed ns s m c ps b args n,
  B.m_handlers m = [] -> prims_ok s -> callees_installed ns s m ->
  CompFn c ps b -> length ps = length args -> entered m c args ->
  let sR := restrict_store ns s in
  let mR := restrict_machine ns s m in
  (exists c' m' k, Sstar sealed (Cfg (Eval (combine ps args) b) [] sR) c' /\
     TN E pt k mR m' /\ (n <= k)%nat /\ MS sR c' m') \/
  (exists m1, Ends E pt sealed sR (Cfg (Eval (combine ps args) b) [] sR) m1 /\
     TStar E pt mR m1).
Proof.
  intros E pt sealed ns s m c ps b args n Hh Hp Hc Hfn Hlen Hent.
  apply call_preservation.
  - apply Com_of_callees; assumption.
  - exact Hfn.
  - exact Hlen.
  - apply entered_restrict. exact Hent.
Qed.

(* ---------- source runs that only call the kept names ---------- *)

Definition evalkl_name (f : name) : bool :=
  match prim_of_name f with Some PEvalKL => true | _ => false end.

Lemma evalkl_excluded : forall f p, evalkl_name f = false -> prim_of_name f = Some p -> p <> PEvalKL.
Proof.
  intros f p He Hp Eq. subst p. unfold evalkl_name in He. rewrite Hp in He. discriminate.
Qed.

Lemma prim_name_fixed : forall p, is_fixed_name (of_string (prim_name p)) = true.
Proof. destruct p; vm_compute; reflexivity. Qed.

Lemma prim_of_name_fixed : forall f p, prim_of_name f = Some p -> is_fixed_name f = true.
Proof.
  intros f p H. unfold prim_of_name in H. apply find_some in H. destruct H as [_ Hq].
  apply text_eqb_eq in Hq. subst f. apply prim_name_fixed.
Qed.

Lemma defun_not_prim : forall sealed s f,
  defun_allowed (jit_rules sealed) s f = true -> prim_of_name f = None.
Proof.
  intros sealed s f H. destruct (prim_of_name f) as [p|] eqn:Hp; [|reflexivity].
  apply prim_of_name_fixed in Hp. unfold defun_allowed, jit_rules in H. cbn in H.
  rewrite Hp in H. cbn in H. discriminate.
Qed.

Fixpoint expr_local (ns : list name) (e : expr) : Prop :=
  match e with
  | ENum _ | EStr _ | ESym _ | EBool _ | ENil | EVar _ => True
  | ELam _ b | EFreeze b | EType b => expr_local ns b
  | ELet _ a b => expr_local ns a /\ expr_local ns b
  | EIf c a b => expr_local ns c /\ expr_local ns a /\ expr_local ns b
  | EAnd a b | EOr a b => expr_local ns a /\ expr_local ns b
  | ECond cs => cls_local ns cs
  | ETrap _ _ | EApp _ _ => False
  | EDefun f _ b => In f ns /\ expr_local ns b
  | ECall f args => keep_name ns f = true /\ evalkl_name f = false /\ args_local ns args
  end
with args_local (ns : list name) (args : list expr) : Prop :=
  match args with [] => True | a :: r => expr_local ns a /\ args_local ns r end
with cls_local (ns : list name) (cs : list (expr * expr)) : Prop :=
  match cs with [] => True | (c, b) :: r => expr_local ns c /\ expr_local ns b /\ cls_local ns r end.

Fixpoint kont_local (ns : list name) (k : list frame) : Prop :=
  match k with
  | [] => True
  | KLet _ b _ :: k => expr_local ns b /\ kont_local ns k
  | KIf a b _ :: k => expr_local ns a /\ expr_local ns b /\ kont_local ns k
  | KAnd b _ :: k => expr_local ns b /\ kont_local ns k
  | KOr b _ :: k => expr_local ns b /\ kont_local ns k
  | KAndR :: k | KOrR :: k => kont_local ns k
  | KCond b rest _ :: k => expr_local ns b /\ cls_local ns rest /\ kont_local ns k
  | KCallArgs f _ rest _ :: k =>
      keep_name ns f = true /\ evalkl_name f = false /\ args_local ns rest /\ kont_local ns k
  | KTrap _ _ :: _ | KHead _ _ :: _ | KArgs _ _ _ _ :: _ | KApply _ :: _ => False
  end.

Definition cfg_local (ns : list name) (c : config) : Prop :=
  (match ctl c with Eval _ e => expr_local ns e | _ => True end) /\ kont_local ns (kont c).

Definition bodies_closed (ns : list name) (s : store) : Prop :=
  forall f ps b, In f ns -> lookup f (gfuns s) = Some (FUser ps b) -> expr_local ns b.

Record stores_agree (ns : list name) (s1 s2 : store) : Prop := {
  sa_heap : heap s1 = heap s2;
  sa_gvals : gvals s1 = gvals s2;
  sa_gfun : forall f, keep_name ns f = true -> lookup f (gfuns s1) = lookup f (gfuns s2)
}.

Definition cfgs_agree (ns : list name) (c1 c2 : config) : Prop :=
  ctl c1 = ctl c2 /\ kont c1 = kont c2 /\ stores_agree ns (mem c1) (mem c2).

Lemma agree_sym : forall ns s1 s2, stores_agree ns s1 s2 -> stores_agree ns s2 s1.
Proof.
  intros ns s1 s2 [Hh Hv Hf]. constructor; auto. intros f Hk. symmetry. apply Hf. exact Hk.
Qed.

Lemma restrict_agrees : forall ns s, stores_agree ns (restrict_store ns s) s.
Proof.
  intros ns s. constructor; cbn; try reflexivity.
  intros f Hk. rewrite lookup_restrict. rewrite Hk. reflexivity.
Qed.

Lemma bodies_closed_agree : forall ns s1 s2,
  stores_agree ns s1 s2 -> bodies_closed ns s1 -> bodies_closed ns s2.
Proof.
  intros ns s1 s2 Ha Hb f ps b Hin Hl. apply Hb; [exact Hin|].
  rewrite (sa_gfun _ _ _ Ha f (keep_in_ns _ _ Hin)). exact Hl.
Qed.

Lemma prims_ok_agree : forall ns s1 s2, stores_agree ns s1 s2 -> prims_ok s1 -> prims_ok s2.
Proof.
  intros ns s1 s2 Ha [H1 H2]. constructor.
  - intros f p Hp. rewrite <- (sa_gfun _ _ _ Ha f (keep_prim _ _ _ Hp)). apply H1. exact Hp.
  - intros f p Hl. apply H2. rewrite (sa_gfun _ _ _ Ha f (keep_prim _ _ _ (H2? ))).
Abort.
