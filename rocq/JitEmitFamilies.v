(* Shen/JIT Phase 2, DRAFT (paint, task r3/paint-emit-families, decision item 10):
   per-family emit rules and their composition, on the Fresh-repaired simulation
   relations of JitEmitInv (SMs with sm_fresh : Fresh m; SM, MS', Ends', EndsSrc' over
   it). PAINT: this file is not yet in scripts/check-shen-jit.sh's FILES, not in
   Audit_Jit, and was not compiled in the drafting checkout (no Rocq 9.3 locally);
   it may not compile. It adds NO axiom. Every family rule below is a hypothesis
   (an alias of JitEmitInv's sim_<X>_statement, which is itself a Definition, not a
   theorem): nothing here proves, or claims to prove, any family. At drafting time
   every Rule_<X> / RuleT_<X> / RuleO_<X> in rocq/JitEmitRule<X>.v is EMPTY, so each
   sim_<X>_statement currently holds vacuously in JitEmitInv's sense; that vacuity
   is not evidence for any family once constructors are added.
   Families found (JitEmitRel hooks C_X/T_X/O_X, JitEmitInv "per family", and the
   seven rocq/JitEmitRule<X>.v files): Eq, Store, Prim, DoFold, Clo, App, Trap.
   One rule per family: EmitRule_<X> below, i.e. all three judgements (Comp value,
   CompT test, CompOp operand) of that family, each as: from a Rule_<X> derivation
   and the same derivation over the IH-carrying relations (Rule_<X>_All over
   (Comp,SimC E pt sealed),(CompT,SimT E pt sealed),(CompOp,SimO E pt sealed),
   (CompOps,SimS E pt sealed),(CompW,SimW E pt sealed),(CompTA,SimA E pt sealed):
   JitEmitInv's SimC/SimT/SimO/SimS/SimW/SimA are discharged over its Section Inv
   variables, so outside JitEmitInv each takes (E, pt, sealed) before the short
   code-indexed relation shape the Rule_<X> files expect),
   the judgement simulates (SimC/SimT/SimO towards Out' over the Fresh SMs).
   Composition proved here (closed, hypothesis-in / hypothesis-out only): bundling
   (emit_families_compose), per-family extraction, the 21 hook dispatches, and
   preservation/call-preservation from an assumed sim'_statement plus
   JitEmitSim.raise_resolve_statement (JitEmitSim.preservation'_of_sim' /
   call_preservation'_of_sim'). The one Admitted is emit_families_compose_sim',
   with its gap on the line above it. Does NOT say: that any EmitRule_<X> is true,
   that lower.shen's output is accepted by any family checker (JitEmitCheck's
   business), or that sim'_statement holds. *)
From Stdlib Require Import List NArith.
From Buri Require Import KLSyntax KLValue JitBytecode JitLowerRel
 JitEmitRuleEq JitEmitRuleStore JitEmitRulePrim JitEmitRuleDoFold JitEmitRuleClo
 JitEmitRuleApp JitEmitRuleTrap JitEmitRel JitEmitInv JitEmitSim.
Import ListNotations.
Module JitEmitFamilies.
Import KLSyntax.KLSyntax KLValue.KLValue JitLowerRel.JitLowerRel
 JitEmitRel.JitEmitRel JitEmitInv.JitEmitInv.
Module B := JitBytecode.JitBytecode.

(* ---------- one rule per family (all hypotheses; none proved here) ---------- *)
(* Eq: `=` with any operands, beyond C_prim's pguard; needs the `=` budget. *)
Definition EmitRule_Eq (E : B.env) (pt : B.tree (B.prim * nat)) (sealed : list name) : Prop :=
 sim_Eq_statement E pt sealed.
(* Store: value/set on globals; <-address, address->, absvector on vectors. *)
Definition EmitRule_Store (E : B.env) (pt : B.tree (B.prim * nat)) (sealed : list name) : Prop :=
 sim_Store_statement E pt sealed.
(* Prim: the remaining primitives stage 0 calls; of IO, get-time only. *)
Definition EmitRule_Prim (E : B.env) (pt : B.tree (B.prim * nat)) (sealed : list name) : Prop :=
 sim_Prim_statement E pt sealed.
(* DoFold: (do X Y) as value-X-then-Y; folded constant lists as one constant. *)
Definition EmitRule_DoFold (E : B.env) (pt : B.tree (B.prim * nat)) (sealed : list name) : Prop :=
 sim_DoFold_statement E pt sealed.
(* Clo: lambda/freeze closures, IClosure/ICapture, nested code bodies. *)
Definition EmitRule_Clo (E : B.env) (pt : B.tree (B.prim * nat)) (sealed : list name) : Prop :=
 sim_Clo_statement E pt sealed.
(* App: dynamic application: call-value/tail-call-value, thaw, apply-all. *)
Definition EmitRule_App (E : B.env) (pt : B.tree (B.prim * nat)) (sealed : list name) : Prop :=
 sim_App_statement E pt sealed.
(* Trap: trap-error: push-handler, protected value, pop-handler, handler code. *)
Definition EmitRule_Trap (E : B.env) (pt : B.tree (B.prim * nat)) (sealed : list name) : Prop :=
 sim_Trap_statement E pt sealed.

(* All seven family rules together, at one (E, pt, sealed). *)
Record AllEmitFamilies (E : B.env) (pt : B.tree (B.prim * nat)) (sealed : list name) : Prop := {
 fam_Eq : EmitRule_Eq E pt sealed;
 fam_Store : EmitRule_Store E pt sealed;
 fam_Prim : EmitRule_Prim E pt sealed;
 fam_DoFold : EmitRule_DoFold E pt sealed;
 fam_Clo : EmitRule_Clo E pt sealed;
 fam_App : EmitRule_App E pt sealed;
 fam_Trap : EmitRule_Trap E pt sealed }.

(* ---------- trivial composition shape (proved, from hypotheses only) ---------- *)
Theorem emit_families_compose : forall E pt sealed,
 EmitRule_Eq E pt sealed -> EmitRule_Store E pt sealed -> EmitRule_Prim E pt sealed ->
 EmitRule_DoFold E pt sealed -> EmitRule_Clo E pt sealed -> EmitRule_App E pt sealed ->
 EmitRule_Trap E pt sealed -> AllEmitFamilies E pt sealed.
Proof. intros E pt sealed HE HS HP HD HC HA HT. constructor; assumption. Qed.

Lemma rule_Eq_of_all : forall E pt sealed, AllEmitFamilies E pt sealed -> EmitRule_Eq E pt sealed.
Proof. intros E pt sealed A. exact (fam_Eq E pt sealed A). Qed.
Lemma rule_Store_of_all : forall E pt sealed, AllEmitFamilies E pt sealed -> EmitRule_Store E pt sealed.
Proof. intros E pt sealed A. exact (fam_Store E pt sealed A). Qed.
Lemma rule_Prim_of_all : forall E pt sealed, AllEmitFamilies E pt sealed -> EmitRule_Prim E pt sealed.
Proof. intros E pt sealed A. exact (fam_Prim E pt sealed A). Qed.
Lemma rule_DoFold_of_all : forall E pt sealed, AllEmitFamilies E pt sealed -> EmitRule_DoFold E pt sealed.
Proof. intros E pt sealed A. exact (fam_DoFold E pt sealed A). Qed.
Lemma rule_Clo_of_all : forall E pt sealed, AllEmitFamilies E pt sealed -> EmitRule_Clo E pt sealed.
Proof. intros E pt sealed A. exact (fam_Clo E pt sealed A). Qed.
Lemma rule_App_of_all : forall E pt sealed, AllEmitFamilies E pt sealed -> EmitRule_App E pt sealed.
Proof. intros E pt sealed A. exact (fam_App E pt sealed A). Qed.
Lemma rule_Trap_of_all : forall E pt sealed, AllEmitFamilies E pt sealed -> EmitRule_Trap E pt sealed.
Proof. intros E pt sealed A. exact (fam_Trap E pt sealed A). Qed.

(* ---------- hook dispatch: a family hook derivation simulates (proved, per family) ----------
   Each is the corresponding component of that family's (assumed) rule; the
   _All premise is exactly what JitEmitRel.Comp_ind' hands a hook case. *)
Lemma hookC_Eq : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e d r r',
 JitEmitRuleEq.JitEmitRuleEq.Rule_Eq Comp CompT CompOp CompOps CompW CompTA c cv g top e d r r' ->
 JitEmitRuleEq.JitEmitRuleEq.Rule_Eq_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e d r r' ->
 SimC E pt sealed c cv g top e d r r'.
Proof. intros E pt sealed A. exact (proj1 (fam_Eq E pt sealed A)). Qed.
Lemma hookT_Eq : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e l r r',
 JitEmitRuleEq.JitEmitRuleEq.RuleT_Eq Comp CompT CompOp CompOps CompW CompTA c cv g top e l r r' ->
 JitEmitRuleEq.JitEmitRuleEq.RuleT_Eq_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e l r r' ->
 SimT E pt sealed c cv g top e l r r'.
Proof. intros E pt sealed A. exact (proj1 (proj2 (fam_Eq E pt sealed A))). Qed.
Lemma hookO_Eq : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e o top2 r r',
 JitEmitRuleEq.JitEmitRuleEq.RuleO_Eq Comp CompT CompOp CompOps CompW CompTA c cv g top e o top2 r r' ->
 JitEmitRuleEq.JitEmitRuleEq.RuleO_Eq_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e o top2 r r' ->
 SimO E pt sealed c cv g top e o top2 r r'.
Proof. intros E pt sealed A. exact (proj2 (proj2 (fam_Eq E pt sealed A))). Qed.

Lemma hookC_Store : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e d r r',
 JitEmitRuleStore.JitEmitRuleStore.Rule_Store Comp CompT CompOp CompOps CompW CompTA c cv g top e d r r' ->
 JitEmitRuleStore.JitEmitRuleStore.Rule_Store_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e d r r' ->
 SimC E pt sealed c cv g top e d r r'.
Proof. intros E pt sealed A. exact (proj1 (fam_Store E pt sealed A)). Qed.
Lemma hookT_Store : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e l r r',
 JitEmitRuleStore.JitEmitRuleStore.RuleT_Store Comp CompT CompOp CompOps CompW CompTA c cv g top e l r r' ->
 JitEmitRuleStore.JitEmitRuleStore.RuleT_Store_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e l r r' ->
 SimT E pt sealed c cv g top e l r r'.
Proof. intros E pt sealed A. exact (proj1 (proj2 (fam_Store E pt sealed A))). Qed.
Lemma hookO_Store : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e o top2 r r',
 JitEmitRuleStore.JitEmitRuleStore.RuleO_Store Comp CompT CompOp CompOps CompW CompTA c cv g top e o top2 r r' ->
 JitEmitRuleStore.JitEmitRuleStore.RuleO_Store_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e o top2 r r' ->
 SimO E pt sealed c cv g top e o top2 r r'.
Proof. intros E pt sealed A. exact (proj2 (proj2 (fam_Store E pt sealed A))). Qed.

Lemma hookC_Prim : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e d r r',
 JitEmitRulePrim.JitEmitRulePrim.Rule_Prim Comp CompT CompOp CompOps CompW CompTA c cv g top e d r r' ->
 JitEmitRulePrim.JitEmitRulePrim.Rule_Prim_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e d r r' ->
 SimC E pt sealed c cv g top e d r r'.
Proof. intros E pt sealed A. exact (proj1 (fam_Prim E pt sealed A)). Qed.
Lemma hookT_Prim : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e l r r',
 JitEmitRulePrim.JitEmitRulePrim.RuleT_Prim Comp CompT CompOp CompOps CompW CompTA c cv g top e l r r' ->
 JitEmitRulePrim.JitEmitRulePrim.RuleT_Prim_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e l r r' ->
 SimT E pt sealed c cv g top e l r r'.
Proof. intros E pt sealed A. exact (proj1 (proj2 (fam_Prim E pt sealed A))). Qed.
Lemma hookO_Prim : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e o top2 r r',
 JitEmitRulePrim.JitEmitRulePrim.RuleO_Prim Comp CompT CompOp CompOps CompW CompTA c cv g top e o top2 r r' ->
 JitEmitRulePrim.JitEmitRulePrim.RuleO_Prim_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e o top2 r r' ->
 SimO E pt sealed c cv g top e o top2 r r'.
Proof. intros E pt sealed A. exact (proj2 (proj2 (fam_Prim E pt sealed A))). Qed.

Lemma hookC_DoFold : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e d r r',
 JitEmitRuleDoFold.JitEmitRuleDoFold.Rule_DoFold Comp CompT CompOp CompOps CompW CompTA c cv g top e d r r' ->
 JitEmitRuleDoFold.JitEmitRuleDoFold.Rule_DoFold_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e d r r' ->
 SimC E pt sealed c cv g top e d r r'.
Proof. intros E pt sealed A. exact (proj1 (fam_DoFold E pt sealed A)). Qed.
Lemma hookT_DoFold : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e l r r',
 JitEmitRuleDoFold.JitEmitRuleDoFold.RuleT_DoFold Comp CompT CompOp CompOps CompW CompTA c cv g top e l r r' ->
 JitEmitRuleDoFold.JitEmitRuleDoFold.RuleT_DoFold_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e l r r' ->
 SimT E pt sealed c cv g top e l r r'.
Proof. intros E pt sealed A. exact (proj1 (proj2 (fam_DoFold E pt sealed A))). Qed.
Lemma hookO_DoFold : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e o top2 r r',
 JitEmitRuleDoFold.JitEmitRuleDoFold.RuleO_DoFold Comp CompT CompOp CompOps CompW CompTA c cv g top e o top2 r r' ->
 JitEmitRuleDoFold.JitEmitRuleDoFold.RuleO_DoFold_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e o top2 r r' ->
 SimO E pt sealed c cv g top e o top2 r r'.
Proof. intros E pt sealed A. exact (proj2 (proj2 (fam_DoFold E pt sealed A))). Qed.

Lemma hookC_Clo : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e d r r',
 JitEmitRuleClo.JitEmitRuleClo.Rule_Clo Comp CompT CompOp CompOps CompW CompTA c cv g top e d r r' ->
 JitEmitRuleClo.JitEmitRuleClo.Rule_Clo_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e d r r' ->
 SimC E pt sealed c cv g top e d r r'.
Proof. intros E pt sealed A. exact (proj1 (fam_Clo E pt sealed A)). Qed.
Lemma hookT_Clo : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e l r r',
 JitEmitRuleClo.JitEmitRuleClo.RuleT_Clo Comp CompT CompOp CompOps CompW CompTA c cv g top e l r r' ->
 JitEmitRuleClo.JitEmitRuleClo.RuleT_Clo_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e l r r' ->
 SimT E pt sealed c cv g top e l r r'.
Proof. intros E pt sealed A. exact (proj1 (proj2 (fam_Clo E pt sealed A))). Qed.
Lemma hookO_Clo : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e o top2 r r',
 JitEmitRuleClo.JitEmitRuleClo.RuleO_Clo Comp CompT CompOp CompOps CompW CompTA c cv g top e o top2 r r' ->
 JitEmitRuleClo.JitEmitRuleClo.RuleO_Clo_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e o top2 r r' ->
 SimO E pt sealed c cv g top e o top2 r r'.
Proof. intros E pt sealed A. exact (proj2 (proj2 (fam_Clo E pt sealed A))). Qed.

Lemma hookC_App : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e d r r',
 JitEmitRuleApp.JitEmitRuleApp.Rule_App Comp CompT CompOp CompOps CompW CompTA c cv g top e d r r' ->
 JitEmitRuleApp.JitEmitRuleApp.Rule_App_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e d r r' ->
 SimC E pt sealed c cv g top e d r r'.
Proof. intros E pt sealed A. exact (proj1 (fam_App E pt sealed A)). Qed.
Lemma hookT_App : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e l r r',
 JitEmitRuleApp.JitEmitRuleApp.RuleT_App Comp CompT CompOp CompOps CompW CompTA c cv g top e l r r' ->
 JitEmitRuleApp.JitEmitRuleApp.RuleT_App_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e l r r' ->
 SimT E pt sealed c cv g top e l r r'.
Proof. intros E pt sealed A. exact (proj1 (proj2 (fam_App E pt sealed A))). Qed.
Lemma hookO_App : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e o top2 r r',
 JitEmitRuleApp.JitEmitRuleApp.RuleO_App Comp CompT CompOp CompOps CompW CompTA c cv g top e o top2 r r' ->
 JitEmitRuleApp.JitEmitRuleApp.RuleO_App_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e o top2 r r' ->
 SimO E pt sealed c cv g top e o top2 r r'.
Proof. intros E pt sealed A. exact (proj2 (proj2 (fam_App E pt sealed A))). Qed.

Lemma hookC_Trap : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e d r r',
 JitEmitRuleTrap.JitEmitRuleTrap.Rule_Trap Comp CompT CompOp CompOps CompW CompTA c cv g top e d r r' ->
 JitEmitRuleTrap.JitEmitRuleTrap.Rule_Trap_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e d r r' ->
 SimC E pt sealed c cv g top e d r r'.
Proof. intros E pt sealed A. exact (proj1 (fam_Trap E pt sealed A)). Qed.
Lemma hookT_Trap : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e l r r',
 JitEmitRuleTrap.JitEmitRuleTrap.RuleT_Trap Comp CompT CompOp CompOps CompW CompTA c cv g top e l r r' ->
 JitEmitRuleTrap.JitEmitRuleTrap.RuleT_Trap_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e l r r' ->
 SimT E pt sealed c cv g top e l r r'.
Proof. intros E pt sealed A. exact (proj1 (proj2 (fam_Trap E pt sealed A))). Qed.
Lemma hookO_Trap : forall E pt sealed, AllEmitFamilies E pt sealed -> forall c cv g top e o top2 r r',
 JitEmitRuleTrap.JitEmitRuleTrap.RuleO_Trap Comp CompT CompOp CompOps CompW CompTA c cv g top e o top2 r r' ->
 JitEmitRuleTrap.JitEmitRuleTrap.RuleO_Trap_All Comp (SimC E pt sealed) CompT (SimT E pt sealed) CompOp (SimO E pt sealed) CompOps (SimS E pt sealed) CompW (SimW E pt sealed) CompTA (SimA E pt sealed) c cv g top e o top2 r r' ->
 SimO E pt sealed c cv g top e o top2 r r'.
Proof. intros E pt sealed A. exact (proj2 (proj2 (fam_Trap E pt sealed A))). Qed.

(* ---------- downstream composition (proved, sim' still an explicit hypothesis) ---------- *)
Theorem emit_families_preservation_of_sim : forall E pt sealed,
 AllEmitFamilies E pt sealed -> sim'_statement E pt sealed ->
 JitEmitSim.JitEmitSim.raise_resolve_statement E pt sealed ->
 preservation'_statement E pt sealed.
Proof.
 intros E pt sealed _ Hs Hr. exact (JitEmitSim.JitEmitSim.preservation'_of_sim' E pt sealed Hs Hr).
Qed.

Theorem emit_families_call_preservation_of_sim : forall E pt sealed,
 AllEmitFamilies E pt sealed -> sim'_statement E pt sealed ->
 JitEmitSim.JitEmitSim.raise_resolve_statement E pt sealed ->
 call_preservation'_statement E pt sealed.
Proof.
 intros E pt sealed _ Hs Hr. exact (JitEmitSim.JitEmitSim.call_preservation'_of_sim' E pt sealed Hs Hr).
Qed.

(* The full composition to the one-step simulation over the Fresh-repaired MS'. *)
Theorem emit_families_compose_sim' : forall E pt sealed,
 AllEmitFamilies E pt sealed -> sim'_statement E pt sealed.
Admitted. (* gap: generic Ret cases blocked (slot-1 EvalCtx, JitEmitSim.evalctx_slot1_void/ms'_slot1_frame; KD'_hbind needs App at Ret) -- not discharged by any family rule as stated. *)

End JitEmitFamilies.
