open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open ShieldTheory FlexRowsTheory;
val _=new_theory "EmitShield";
Theorem literal_flex:
 ∀z. flex p q N l (literalK z) r (literalK z)
Proof
 Induct >> simp [literalK_def] >> rpt gen_tac >>
 REPEAT (FIRST [irule flex_prim,irule flex_pair,conj_tac,first_assum ACCEPT_TAC,
  irule flex_value >> simp [leaf_def]])
QED
Theorem literal_closed:
 ∀z. used (literalK z) = []
Proof Induct >> simp [literalK_def,used_def]
QED
Theorem emit_used:
 ∀e. used (emitK e) = used e
Proof Induct >> simp [emitK_def,used_def,literal_closed]
QED
Theorem emit_cap:
 captures arg (emitK b) l = captures arg b l
Proof simp [captures_def,used_def,emit_used]
QED
Theorem emit_flex:
 ∀a b. edit a b ⇒ ∀l r. agree l b r ⇒ flex p q N l (emitK a) r (emitK b)
Proof
 ho_match_mp_tac edit_strongind >> rpt conj_tac >> rpt strip_tac >> simp [emitK_def]
 >- (irule flex_value >> fs [agree_def,used_def,leaf_def] >> metis_tac [])
 >- (irule flex_value >> simp [leaf_def,literalK_def])
 >- simp [literal_flex]
 >- (irule flex_pair >> fs [agree_def,used_def] >> metis_tac [])
 >- (irule flex_seq >> fs [agree_def,used_def] >> metis_tac [])
 >- (irule flex_invoke >> fs [agree_def,used_def] >> metis_tac [])
 >- (irule flex_prim >> fs [agree_def,used_def])
 >- (irule flex_branch >> fs [agree_def,used_def] >> metis_tac [])
 >- (irule flex_yes >> simp [leaf_def,literalK_def])
 >- (irule flex_no >> simp [leaf_def,literalK_def])
 >> Cases_on ‘arg’
 >- (irule flex_thunk >> simp [emit_cap] >> conj_tac >- metis_tac [cap_same] >>
     drule_all cap_agree >> simp [agree_def,used_def,MEM_FILTER])
 >> irule flex_lambda >> simp [emit_cap] >> metis_tac [cap_same,extend,cap_agree]
QED

val _=export_theory();

