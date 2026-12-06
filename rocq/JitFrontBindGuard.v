(* Shen/JIT Phase 2, paint (decision item 8): guarded bound-now sites.

   DRAFT -- paint only. This file has NOT been compiled in this worktree
   (no local Rocq; Docker and buri-lps were not used for this draft), so it
   may not compile. It is not registered in Audit_Jit, audit.d or modules.d,
   and it changes no existing statement.

   The unguarded statement JitFrontD.bind_site_sound_statement stands, and
   stands refuted (JitFrontInline.bind_site_unsound,
   JitFrontProlog.bind_site_unsound): bind_site accepts a frozen body
   (freeze id_key), which on the source side reads the frozen closure's own
   identity cell (KLPort.id_key, bound by the tagged closure environment)
   and on the target side reads the caller's id_key. The guarded checker
   JitFrontInline.bind_site_g rejects exactly that shape, by
   forallb (fun n => negb (reads_id n)) over the normalised arguments.

   HERE:
   - bind_site_sound_g_statement: the guarded replacement statement, over
     bind_site_g, with the same premises and conclusion as
     bind_site_sound_statement. Stated here, NOT in JitFrontD.v (that file
     is D00's; decision item 8 leaves its edit to its owner).
   - bind_site_sound_g: proved from the components of an accepted
     bind_site_g site, modulo the single Admitted gap below.
   - bind_site_g_cx_rejected: the guarded checker refuses the refuted
     counterexample's site (re-export of JitFrontInline.bind_site_g_cx).

   THE GAP (one Admitted lemma, one line): inl_eq_bind_gap -- soundness of
   JitFrontD.inl_eq at bind_site's seeded substitution/renaming (the fourth
   parameter thawed in place as the frozen body, the first three renamed to
   the expansion's lets, letdo on), given the frozen body does not read
   id_key. inl_eq also admits integer substitution, folding (fold = true)
   and depth cuts, and none of aeq_sound (alpha only), beq_sound
   (JitFrontProlog: alpha + thaw + let-as-do only) or bind_rule_sound
   (a different checker, whose extra premises -- the expansion's names
   disjoint from the scope g, p4 not id_key by binder check, the kernel do
   read from D by lookup shape -- bind_site does not supply) covers it.

   No Axiom, no other Admitted. Nothing here weakens an existing theorem:
   the refuted statement and both refutations are untouched. *)

From Stdlib Require Import List ZArith NArith PArith Bool String.
From Buri Require Import KLSyntax KLValue KLSemantics KLPort JitKRef JitFrontD JitFrontInline JitFrontProlog.
Import ListNotations.
Set Warnings "-notation-for-abbreviation".
Module JitFrontBindGuard.
Import KLSyntax.KLSyntax KLValue.KLValue KLSemantics.KLSemantics KLPort.KLPort JitKRef.JitKRef.
Module F := JitFrontD.JitFrontD.
Module I := JitFrontInline.JitFrontInline.

Section Guarded.
Variables (sealed : list name) (D : list (name * fundef)).

(* The guarded replacement for F.bind_site_sound_statement (decision item 8):
   same premises, same conclusion, bind_site_g for bind_site. *)
Definition bind_site_sound_g_statement : Prop := forall fold g args0 nargs e,
 D_wf sealed D ->
 (fold = true -> F.D_prims_fold D) -> F.D_has_kernel_do D ->
 I.bind_site_g fold D nargs e = true ->
 Forall2 (KRef sealed D g) args0 nargs ->
 KRef sealed D g (ECall F.bind_name args0) e.

(* The guard, read off for the one argument shape bind_site accepts: the
   frozen body does not read id_key. *)
Lemma bind_site_g_frozen_not_id_key : forall fold x y b ex e,
 I.bind_site_g fold D [x; y; b; EFreeze ex] e = true ->
 bound (fv ex) KLPort.id_key = false.
Proof.
 intros fold x y b ex e H. unfold I.bind_site_g in H.
 apply andb_prop in H as [Hg _]. cbn [forallb] in Hg.
 apply andb_prop in Hg as [_ Hg]. apply andb_prop in Hg as [_ Hg].
 apply andb_prop in Hg as [_ Hg]. apply andb_prop in Hg as [Hg _].
 unfold I.reads_id in Hg. apply negb_true_iff in Hg. exact Hg.
Qed.

(* The components of an accepted guarded site, in the shape the gap and the
   theorem consume. Mechanical inversion of F.bind_site's match. *)
Lemma bind_site_g_inv : forall fold nargs e,
 I.bind_site_g fold D nargs e = true ->
 exists x y b ex a1 x' a2 y' a3 b' N p1 p2 p3 p4 eB,
 nargs = [x; y; b; EFreeze ex] /\ e = ELet a1 x' (ELet a2 y' (ELet a3 b' N)) /\
 lookup F.bind_name D = Some (FUser [p1; p2; p3; p4] eB) /\
 nodupb [p1; p2; p3; p4] = true /\ scoped [p1; p2; p3; p4] eB = true /\
 F.expr_eqb x x' = true /\ F.expr_eqb y y' = true /\ F.expr_eqb b b' = true /\
 F.fresh_seq [] [(a1, x'); (a2, y'); (a3, b')] = true /\
 F.binder_ok p1 a1 = true /\ F.binder_ok p2 a2 = true /\ F.binder_ok p3 a3 = true /\
 F.disjoint (fv ex) [a1; a2; a3] = true /\
 bound (fv ex) KLPort.id_key = false /\
 F.inl_eq (S (F.dsize eB)) fold true D [(p4, F.SFrozen ex)]
   [(p3, a3); (p2, a2); (p1, a1)] eB N = true.
Proof.
 intros fold nargs e Hg.
 assert (Hsite : F.bind_site fold D nargs e = true).
 { unfold I.bind_site_g in Hg. apply andb_prop in Hg as [_ H]. exact H. }
 unfold F.bind_site in Hsite.
 destruct (lookup F.bind_name D) as [fd|] eqn:HL; cbn in Hsite; [|discriminate Hsite].
 destruct fd as [q|ps eB]; cbn in Hsite; [discriminate Hsite|].
 destruct ps as [|p1 [|p2 [|p3 [|p4 ps5]]]]; cbn in Hsite; try discriminate Hsite.
 destruct ps5 as [|pextra prest]; simpl in Hsite;
   [ | repeat (first [rewrite andb_false_r in Hsite | rewrite andb_false_l in Hsite]); discriminate Hsite].
 destruct nargs as [|x [|y [|b [|fz nargs5]]]]; cbn in Hsite; try discriminate Hsite.
 destruct nargs5 as [|extra rest]; simpl in Hsite;
   [ | destruct fz; simpl in Hsite; discriminate Hsite].
 destruct fz as [n|t|s|bo| |v|w u|a x'|c aa bb|aa bb|aa bb|cl|bd h|ex|ty|fn fps fb|hd args|f args];
   cbn in Hsite; try discriminate Hsite.
 destruct e as [n|t|s|bo| |v|w u|a1 x' e1|c aa bb|aa bb|aa bb|cl|bd h|fr|ty|fn fps fb|hd args|f args];
   simpl in Hsite; try (rewrite andb_false_r in Hsite; discriminate Hsite).
 destruct e1 as [n|t|s|bo| |v|w u|a2 y' e2|c aa bb|aa bb|aa bb|cl|bd h|fr|ty|fn fps fb|hd args|f args];
   simpl in Hsite; try (rewrite andb_false_r in Hsite; discriminate Hsite).
 destruct e2 as [n|t|s|bo| |v|w u|a3 b' N|c aa bb|aa bb|aa bb|cl|bd h|fr|ty|fn fps fb|hd args|f args];
   simpl in Hsite; try (rewrite andb_false_r in Hsite; discriminate Hsite).
 repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? H] end.
 rename H into Hinl.
 assert (ND : nodupb [p1; p2; p3; p4] = true).
 { unfold nodupb. cbn. repeat (apply andb_true_intro; split); try assumption; reflexivity. }
 assert (Fs : F.fresh_seq [] [(a1, x'); (a2, y'); (a3, b')] = true).
 { unfold F.fresh_seq. cbn. repeat (apply andb_true_intro; split); try assumption; reflexivity. }
 pose proof (bind_site_g_frozen_not_id_key fold x y b ex
   (ELet a1 x' (ELet a2 y' (ELet a3 b' N))) Hg) as Nid.
 exists x, y, b, ex, a1, x', a2, y', a3, b', N, p1, p2, p3, p4, eB.
 repeat split; try assumption; try reflexivity.
Qed.

(* GAP: soundness of inl_eq at bind_site's seeded thaw, given the frozen body does not read id_key. *)
Lemma inl_eq_bind_gap : forall fold g args0 x y b ex a1 x' a2 y' a3 b' N p1 p2 p3 p4 eB,
 D_wf sealed D -> (fold = true -> F.D_prims_fold D) -> F.D_has_kernel_do D ->
 lookup F.bind_name D = Some (FUser [p1; p2; p3; p4] eB) ->
 nodupb [p1; p2; p3; p4] = true -> scoped [p1; p2; p3; p4] eB = true ->
 F.expr_eqb x x' = true -> F.expr_eqb y y' = true -> F.expr_eqb b b' = true ->
 F.fresh_seq [] [(a1, x'); (a2, y'); (a3, b')] = true ->
 F.binder_ok p1 a1 = true -> F.binder_ok p2 a2 = true -> F.binder_ok p3 a3 = true ->
 F.disjoint (fv ex) [a1; a2; a3] = true -> bound (fv ex) KLPort.id_key = false ->
 F.inl_eq (S (F.dsize eB)) fold true D [(p4, F.SFrozen ex)]
   [(p3, a3); (p2, a2); (p1, a1)] eB N = true ->
 Forall2 (KRef sealed D g) args0 [x; y; b; EFreeze ex] ->
 KRef sealed D g (ECall F.bind_name args0) (ELet a1 x' (ELet a2 y' (ELet a3 b' N))).
Proof. Admitted.

Theorem bind_site_sound_g : bind_site_sound_g_statement.
Proof.
 intros fold g args0 nargs e Dw Hfold Hdo Hg Hargs.
 destruct (bind_site_g_inv fold nargs e Hg) as
  (x & y & b & ex & a1 & x' & a2 & y' & a3 & b' & N & p1 & p2 & p3 & p4 & eB &
   -> & -> & L & ND & Sc & Ex & Ey & Eb & Fs & B1 & B2 & B3 & Dj & Nid & Hinl).
 eapply inl_eq_bind_gap; eassumption.
Qed.

End Guarded.

(* The guarded checker refuses the site bind_site_unsound refutes through.
   Checker behaviour on the counterexample, not soundness evidence. *)
Example bind_site_g_cx_rejected :
 I.bind_site_g false JitFrontInline.JitFrontInline.D_bx
   JitFrontInline.JitFrontInline.nargs_bx JitFrontInline.JitFrontInline.e_bx = false.
Proof. exact JitFrontInline.JitFrontInline.bind_site_g_cx. Qed.

End JitFrontBindGuard.
