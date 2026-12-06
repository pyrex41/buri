(* Shen/JIT Phase 2, paint (decision item 8): the GUARDED inline-site statement.

   DRAFT -- may not compile. Not registered in Audit_Jit, modules.d or
   scripts/check-shen-jit.sh, and no compile was run for this file (see
   docs/paint/inline-guard.md). No new axiom is declared in this file; the
   single Admitted below is an admitted theorem, i.e. an assumption a later
   audit would print, and it must be discharged or the file dropped before
   anything here is counted as proved.

   What this file does, and does not do:
   - It states inline_site_sound_g over the guarded checker
     JitFrontInline.inl_site_g (inl_site plus: no normalised argument is an
     EFreeze whose body reads KLPort.id_key free). It does NOT change
     JitFrontD.inline_site_sound_statement, whose meaning and refutation
     (JitFrontInline.inline_site_unsound) stand exactly as they were.
   - Proved here (subject to the draft compiling): the guard only strengthens
     the checker (inl_site_g_site, by JitFrontInline.inl_site_g_inl_site), the
     guard is exactly the no-id_key condition on the arguments
     (inl_site_g_no_reads_id), and the guarded checker rejects the refuting
     counterexample site (inline_site_g_rejects_cx).
   - NOT proved: inline_site_sound_g itself. The proof attempt below gets as
     far as unfolding the guard and the hypotheses; the remaining step is the
     whole inl_eq-to-KRef argument (integer substitution, thaw-with, depth
     cut, fold, letdo), for which no KRef lemma exists yet -- aeq_sound covers
     only inl_eq's alpha-equivalence core. That step is left Admitted with a
     one-line gap note, as a placeholder for the F-inline owner, not as a
     discharge of decision item 8. *)
From Stdlib Require Import List ZArith NArith PArith Bool String Lia.
From Buri Require Import Observation KLSyntax KLValue KLSemantics KLPort JitBytecode JitProfile JitLowerRel JitLowerKont JitLowerPrim JitLowerStep JitLowerThm JitLowerCheck JitKRef JitKRefGround JitKRefBase JitKRefCompatClo JitKRefPrim JitKRefCompatCtl JitKRefCompatCall JitKRefFv JitKRefFund JitLowerStage0 JitNorm JitNormStage0 JitFrontD JitFrontInline.
Import ListNotations.
Set Warnings "-notation-for-abbreviation".
Module JitFrontInlineGuard.
Import Observation.Observation KLSyntax.KLSyntax KLValue.KLValue KLSemantics.KLSemantics KLPort.KLPort
 JitProfile.JitProfile JitLowerRel.JitLowerRel JitKRef.JitKRef.
Module F := JitFrontD.JitFrontD.
Module J := JitFrontInline.JitFrontInline.

(* The guarded counterpart of F.inline_site_sound_statement (JitFrontD.v,
   Section SiteSound): identical premises and conclusion, with the checker
   F.inl_site replaced by the guarded J.inl_site_g. The unguarded Definition
   is not touched, renamed or re-stated here. *)
Definition inline_site_sound_g_statement (sealed : list name) (D : list (name * fundef)) : Prop :=
 forall fold letdo g f args0 nargs e,
  D_wf sealed D ->
  (fold = true -> F.D_prims_fold D) -> (letdo = true -> F.D_has_kernel_do D) ->
  J.inl_site_g fold letdo D f nargs e = true ->
  Forall2 (KRef sealed D g) args0 nargs ->
  KRef sealed D g (ECall f args0) e.

(* The guard only strengthens the checker: a guarded site is an unguarded site.
   (This is J.inl_site_g_inl_site, re-stated so this file's proved content does
   not depend on a reader finding it in JitFrontInline.) *)
Lemma inl_site_g_site : forall fold letdo D f nargs e,
 J.inl_site_g fold letdo D f nargs e = true -> F.inl_site fold letdo D f nargs e = true.
Proof. exact J.inl_site_g_inl_site. Qed.

(* The guard half of a guarded site, isolated: no normalised argument is a
   frozen term reading id_key. This is the exact shape the two refutations
   (J.inline_site_unsound, J.bind_site_unsound) exploit on the target side. *)
Lemma inl_site_g_no_reads_id : forall fold letdo D f nargs e,
 J.inl_site_g fold letdo D f nargs e = true ->
 forallb (fun n => negb (J.reads_id n)) nargs = true.
Proof.
 intros fold letdo D f nargs e H. unfold J.inl_site_g in H.
 apply andb_prop in H as [H _]. exact H.
Qed.

(* The guarded checker rejects the inline counterexample site that
   J.cx_not_KRef proves is not a KRef pair (the unguarded checker accepts it:
   J.inl_site_cx). *)
Example inline_site_g_rejects_cx :
 J.inl_site_g false false J.D_cx J.f_cx [J.xfz] (EVar id_key) = false.
Proof. exact J.inl_site_g_cx. Qed.

Theorem inline_site_sound_g : forall sealed D, inline_site_sound_g_statement sealed D.
Proof.
 intros sealed D fold letdo g f args0 nargs e Hwf Hfold Hletdo Hg Hargs.
 pose proof (inl_site_g_site fold letdo D f nargs e Hg) as _Hsite.
 pose proof (inl_site_g_no_reads_id fold letdo D f nargs e Hg) as _Hguard.
 (* GAP: no KRef lemma relates inl_eq's SInt/SFrozen/depth-cut/fold/letdo cases to a call; the guard removes only the id_key thaw case. *)
Admitted.

End JitFrontInlineGuard.
