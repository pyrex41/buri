(* Emit families on the Fresh-repaired SMs (decision item 10, approved 2026-11-12).
   Each family's three hooks are still empty. Rule_*_False, proved in that family's own file,
   eliminates a derivation. sim_*_proved discharges JitEmitInv.sim_*_statement from that fact.
   It is not an alias: the proof is the elimination. comp_old_* composes the seven eliminations
   through Comp_ind'. Every JitEmitRel derivation is a JitLowerRel derivation, because each hook
   case is impossible. out'_of_msr lifts one old-fragment source step, the machine unchanged, to
   Out' when the machine is Fresh and StoreRel holds.
   Does NOT prove sim'_statement, preservation'_statement, call_preservation'_statement or
   call_preservation_src'_statement. A generic proof of sim' is still blocked on the Ret cases
   (JitEmitSim.evalctx_slot1_void, ms'_slot1_frame, and KD'_hbind against sim_App, which speaks
   of Eval states only). No constructor was added. = beyond pguard, value/set and the vector
   primitives, the primitives frame_prim adds, do and folded constants, closures, dynamic
   application and trap-error are not proved rules. *)
From Stdlib Require Import List NArith.
From Buri Require Import KLSyntax KLValue JitBytecode JitLowerRel JitLowerStep JitEmitRel JitEmitInv.
Import ListNotations.
Module JitEmitFamilies.
Module Old := JitLowerRel.JitLowerRel.
Import KLSyntax.KLSyntax KLValue.KLValue JitLowerStep.JitLowerStep JitEmitRel.JitEmitRel JitEmitInv.JitEmitInv.
Module B := JitBytecode.JitBytecode.

Ltac fam_one H :=
  first [ exact (JitEmitRuleEq.Rule_Eq_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleEq.RuleT_Eq_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleEq.RuleO_Eq_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleStore.Rule_Store_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleStore.RuleT_Store_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleStore.RuleO_Store_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRulePrim.Rule_Prim_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRulePrim.RuleT_Prim_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRulePrim.RuleO_Prim_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleDoFold.Rule_DoFold_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleDoFold.RuleT_DoFold_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleDoFold.RuleO_DoFold_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleClo.Rule_Clo_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleClo.RuleT_Clo_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleClo.RuleO_Clo_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleApp.Rule_App_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleApp.RuleT_App_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleApp.RuleO_App_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleTrap.Rule_Trap_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleTrap.RuleT_Trap_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (JitEmitRuleTrap.RuleO_Trap_False _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) ].

Ltac fam_false := intros; exfalso; match goal with H : _ |- _ => fam_one H end.
Ltac old_cons := intros; econstructor; eauto 30.

Lemma sim_Eq_proved : forall E pt sealed, sim_Eq_statement E pt sealed.
Proof. intros E pt sealed. unfold sim_Eq_statement. split; [|split]; intros; exfalso; fam_false. Qed.
Lemma sim_Store_proved : forall E pt sealed, sim_Store_statement E pt sealed.
Proof. intros E pt sealed. unfold sim_Store_statement. split; [|split]; intros; exfalso; fam_false. Qed.
Lemma sim_Prim_proved : forall E pt sealed, sim_Prim_statement E pt sealed.
Proof. intros E pt sealed. unfold sim_Prim_statement. split; [|split]; intros; exfalso; fam_false. Qed.
Lemma sim_DoFold_proved : forall E pt sealed, sim_DoFold_statement E pt sealed.
Proof. intros E pt sealed. unfold sim_DoFold_statement. split; [|split]; intros; exfalso; fam_false. Qed.
Lemma sim_Clo_proved : forall E pt sealed, sim_Clo_statement E pt sealed.
Proof. intros E pt sealed. unfold sim_Clo_statement. split; [|split]; intros; exfalso; fam_false. Qed.
Lemma sim_App_proved : forall E pt sealed, sim_App_statement E pt sealed.
Proof. intros E pt sealed. unfold sim_App_statement. split; [|split]; intros; exfalso; fam_false. Qed.
Lemma sim_Trap_proved : forall E pt sealed, sim_Trap_statement E pt sealed.
Proof. intros E pt sealed. unfold sim_Trap_statement. split; [|split]; intros; exfalso; fam_false. Qed.

Definition motC (c : B.code) (cv : list name) (g : Old.env) (top : N) (e : expr) (d : Old.dest)
    (r r' : list B.instr) : Prop :=
  Old.Comp c g top e d r r'.
Definition motT (c : B.code) (cv : list name) (g : Old.env) (top : N) (e : expr) (l : N)
    (r r' : list B.instr) : Prop :=
  Old.CompT c g top e l r r'.
Definition motO (c : B.code) (cv : list name) (g : Old.env) (top : N) (e : expr) (o : B.operand) (top2 : N)
    (r r' : list B.instr) : Prop :=
  Old.CompOp c g top e o top2 r r'.
Definition motS (c : B.code) (cv : list name) (g : Old.env) (top : N) (es : list expr) (os : list B.operand)
    (r r' : list B.instr) : Prop :=
  Old.CompOps c g top es os r r'.
Definition motW (c : B.code) (cv : list name) (g : Old.env) (s : N) (es : list expr)
    (r r' : list B.instr) : Prop :=
  Old.CompW c g s es r r'.
Definition motA (c : B.code) (cv : list name) (g : Old.env) (s t : N) (es : list expr) (ms : list (N * N))
    (r r' : list B.instr) : Prop :=
  Old.CompTA c g s t es ms r r'.

Lemma comp_old_C : forall c cv g top e d r r', Comp c cv g top e d r r' -> Old.Comp c g top e d r r'.
Proof. apply (Comp_ind' motC motT motO motS motW motA); all: first [fam_false | old_cons]. Qed.
Lemma comp_old_T : forall c cv g top e l r r', CompT c cv g top e l r r' -> Old.CompT c g top e l r r'.
Proof. apply (CompT_ind' motC motT motO motS motW motA); all: first [fam_false | old_cons]. Qed.
Lemma comp_old_O : forall c cv g top e o top2 r r', CompOp c cv g top e o top2 r r' -> Old.CompOp c g top e o top2 r r'.
Proof. apply (CompOp_ind' motC motT motO motS motW motA); all: first [fam_false | old_cons]. Qed.
Lemma comp_old_S : forall c cv g top es os r r', CompOps c cv g top es os r r' -> Old.CompOps c g top es os r r'.
Proof. apply (CompOps_ind' motC motT motO motS motW motA); all: first [fam_false | old_cons]. Qed.
Lemma comp_old_W : forall c cv g s es r r', CompW c cv g s es r r' -> Old.CompW c g s es r r'.
Proof. apply (CompW_ind' motC motT motO motS motW motA); all: first [fam_false | old_cons]. Qed.
Lemma comp_old_A : forall c cv g s t es ms r r', CompTA c cv g s t es ms r r' -> Old.CompTA c g s t es ms r r'.
Proof. apply (CompTA_ind' motC motT motO motS motW motA); all: first [fam_false | old_cons]. Qed.

(* A source step at an unchanged Fresh machine is an Out' step. Not the machine-moving branch
   of JitLowerStep.Out, and not a final state. *)
Lemma out'_of_msr : forall (E : B.env) (pt : B.tree (B.prim * nat)) (sealed : list name) mu s c c' m,
  MS s c m -> StoreRel mu s m -> Fresh m -> Sstar sealed c c' -> (msr c' < msr c)%nat -> MS s c' m ->
  Out' E pt sealed mu c m.
Proof.
  intros E pt sealed mu s c c' m Hms Sr Fs Ss Lt Hms'.
  eapply O'_step with (c' := c') (m' := m) (mu' := mu).
  - exact Ss.
  - right. split; [reflexivity | exact Lt].
  - destruct Sr as [Pb _]. split; [apply incl_refl | exact Pb].
  - apply ms_embed; assumption.
Qed.
End JitEmitFamilies.
