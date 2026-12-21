open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open ShieldTheory AnchorsTheory LinkTheory CoreReadTheory RawTheory ProducingTheory IssuedTheory DirectCertTheory DerivationsTheory ReadyTheory PrimitivesTheory NoFoldTheory ActiveKeysTheory;
val _=new_theory "ShieldDrive";
Theorem regular_pack:
 ∀vs a. higher vs a ⇒ regular (pack a)
Proof ho_match_mp_tac higher_ind >> simp [pack_def,opTag_def,regular_def,plain_def,quoteD_def]
QED
val sc=REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons));
Theorem scan_pack:
 ∀vs a. higher vs a ⇒ scan F (pack a) []
Proof
 ho_match_mp_tac higher_ind >> simp [pack_def,opTag_def,scan_atom,scan_quote] >>
 rpt strip_tac >> irule scan_compound >> simp [] >>
 REPEAT (irule sc >> simp [scan_nil,scan_quote,scan_atom])
QED
Theorem link_pack:
 ∀vs a. higher vs a ⇒ relates tab a (pack a)
Proof
 ho_match_mp_tac higher_ind >> simp [pack_def,opTag_def,relates_var,relates_quote,
  relates_seq,relates_more,relates_empty,relates_invoke,relates_cond,relates_lam] >>
 rpt strip_tac >> irule relates_prim >> simp [opTag_def,relates_more,relates_empty]
QED
Definition slots_def:
 slots vs ns ps ⇔ ∀x. MEM x vs ⇒ binding (Sym x) ns ps (Sym x)
End
Theorem push_slot:
 slots vs ns ps ⇒ slots (x::vs) (Cell (Sym x) ns) (Cell (Sym 9) ps)
Proof simp [slots_def] >> rpt strip_tac >> Cases_on ‘x=x'’ >> gvs [binding_dynamic] >> irule binding_skip >> simp []
QED
Theorem dyn_var:
 slots vs ns ps ∧ MEM x vs ⇒ derives F (Sym x) ns ps h (Sym x)
Proof metis_tac [slots_def,derives_variable,wlookup_run]
QED
Theorem binary_rule:
 (k = Sym 126 ∨ k = Sym 134) ∧ regular v ∧ regular w ∧
 derives F a ns ps h v ∧ derives F b ns ps h w ⇒
 derives F (Cell k (Cell a (Cell b Nil))) ns ps h (Cell k (Cell v (Cell w Nil)))
Proof
 strip_tac >> gvs [] >> irule derives_prim >> simp [] >> qexists_tac ‘Cell v (Cell w Nil)’ >>
 simp [derives_cons,derives_nil,keep_primitive] >> gvs [keep_primitive]
QED
Theorem compiled:
 ∀vs a. higher vs a ⇒ ∀ns ps. slots vs ns ps ⇒
 derives F (pack (shield F a)) ns ps h (pack (shield T a))
Proof
 ho_match_mp_tac higher_strongind >>
 simp [shield_def,pack_def,opTag_def,REWRITE_RULE [enc_def] derives_quote] >>
 rpt strip_tac
 >- metis_tac [dyn_var]
 >- (irule binary_rule >> metis_tac [regular_pack,shield_higher])
 >- (irule binary_rule >> metis_tac [regular_pack,shield_higher])
 >- (irule (REWRITE_RULE [enc_def] derives_perform) >> simp [])
 >- (irule (REWRITE_RULE [enc_def] derives_yes) >> simp [REWRITE_RULE [enc_def] derives_quote])
 >- (irule (REWRITE_RULE [enc_def] derives_no) >> simp [REWRITE_RULE [enc_def] derives_quote])
 >- (irule (REWRITE_RULE [enc_def] derives_open) >> simp [] >> metis_tac [dyn_var])
 >> irule (REWRITE_RULE [enc_def] derives_lambda) >>
 ‘slots (x::vs) (Cell (Sym x) ns) (Cell (Sym 9) ps)’ by metis_tac [push_slot] >>
 Cases_on ‘used (Lam i (SOME x) a)’ >> simp [anchor_def,pack_def] >>
 ‘MEM h' (used (Lam i (SOME x) a))’ by simp [] >>
 ‘MEM h' vs’ by metis_tac [scope_higher,higher_lambda] >>
 irule binary_rule >> simp [] >> ‘regular (Sym h')’ by simp [regular_def,plain_def] >>
 metis_tac [regular_pack,dyn_var,shield_higher,MEM]
QED
val _=export_theory();

