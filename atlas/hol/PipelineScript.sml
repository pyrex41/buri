open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
     ClockTheory InlineTheory GenerateTheory LinkTheory;
val _=new_theory "Pipeline";

(* One deterministic IR value is returned at all sufficiently large machine
   depths. The bound and private allocation history can depend on the world. *)
Definition emits_def:
 emits p i input v ⇔
   ∀w. ∃b h. frame F w h ∧ h.events = w.events ∧
     ∀m. b ≤ m ⇒ goK p i [input] m w = (OK v,h)
End
Theorem unique_output:
 emits p i x v ∧ emits p i x u ⇒ v = u
Proof
 simp [emits_def] >> strip_tac >>
 pop_assum (qspec_then ‘initial’ strip_assume_tac) >>
 qpat_x_assum ‘∀w. _’ (qspec_then ‘initial’ strip_assume_tac) >>
 ‘b ≤ b + b' ∧ b' ≤ b + b'’ by decide_tac >>
 ‘goK p i [x] (b+b') initial = (OK v,h') ∧
  goK p i [x] (b+b') initial = (OK u,h)’ by metis_tac [] >> fs []
QED
Definition builds_def:
 builds p i input q j ⇔ ∃v ir. emits p i input v ∧ linked v j ir ∧ decodeK ir = q
End
Theorem stage_intro:
 emits p i x v ⇒ linked v j ir ⇒ decodeK ir = q ⇒ builds p i x q j
Proof simp [builds_def] >> metis_tac []
QED
Definition pipeline_def:
 pipeline gen gi lang compiler ci cfg member mi source si ⇔
   builds gen gi lang compiler ci ∧
   builds compiler ci cfg member mi ∧
   (∀d w obs. completes source si [cfg;d] w obs ⇔ completes member mi [d] w obs)
End
Theorem pipeline_intro:
 builds gen gi lang compiler ci ⇒ builds compiler ci cfg member mi ⇒
 (∀d w obs. completes source si [cfg;d] w obs ⇔ completes member mi [d] w obs) ⇒
 pipeline gen gi lang compiler ci cfg member mi source si
Proof simp [pipeline_def]
QED
val _=export_theory();
