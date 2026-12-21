open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open ShieldTheory AnchorsTheory LinkTheory CoreReadTheory RawTheory ProducingTheory IssuedTheory DirectCertTheory DerivationsTheory ReadyTheory PrimitivesTheory NoFoldTheory ActiveKeysTheory;
open ShieldDriveTheory WorkProofTheory AgendaTheory ActiveSearchTheory pred_setTheory;
open EmitShieldTheory LiteralTheory EscapingTheory EquivarianceTheory RetimingTheory FlexRowsTheory DialogTheory;
open GrammarTheory;
val _=new_theory "KeyReplay";
Definition dynamicNames_def:
 (dynamicNames [] ps = []) ∧
 (dynamicNames (x::xs) [] = []) ∧
 (dynamicNames (x::xs) (pat::ps) =
  if pat = Sym 9 then x::dynamicNames xs ps else dynamicNames xs ps)
End
Theorem sub_names:
 ∀xs ps x. MEM x (dynamicNames xs ps) ⇒ MEM x xs
Proof Induct >> Cases_on ‘ps’ >> simp [dynamicNames_def] >> rw [] >> fs [] >> metis_tac []
QED
Theorem dynamic_slots:
 ∀xs ps. ALL_DISTINCT xs ⇒ slots (dynamicNames xs ps) (formals xs) (enc ps)
Proof
 Induct >> Cases_on ‘ps’ >> simp [slots_def,dynamicNames_def] >>
 rpt gen_tac >> strip_tac >> gen_tac >>
 PURE_ONCE_REWRITE_TAC [formals_def] >> simp [enc_def] >>
 Cases_on ‘x = h'’ >> gvs [binding_dynamic] >> rw [] >> gvs [binding_dynamic] >>
 TRY (metis_tac [sub_names] >> NO_TAC) >> irule binding_skip >> fs [slots_def,formals_def]
QED
Theorem prune_parameters:
 ∀xs ps vs. LENGTH xs = LENGTH ps ∧ LIST_REL holds ps vs ⇒
 parametersD (formals xs) (enc ps) (formals (prune ps xs))
Proof
 Induct >> Cases_on ‘ps’ >> simp [prune_def,formals_def,enc_def,parametersD_empty] >>
 rpt strip_tac >> res_tac >>
 qpat_x_assum ‘holds _ _’ (strip_assume_tac o PURE_ONCE_REWRITE_RULE [holds_cases]) >>
 gvs [staticD_def,quoteD_def,shapeD_def,formals_def,enc_def] >>
 metis_tac [parametersD_dynamic,parametersD_shaped,REWRITE_RULE [enc_def] parametersD_static]
QED
Theorem pruned_slot:
 ∀xs ps vs. ALL_DISTINCT xs ∧ LENGTH xs = LENGTH ps ∧ LIST_REL holds ps vs ⇒
 ∀x. MEM x (dynamicNames xs ps) ⇒
 ∃v. ALOOKUP (ZIP (xs,vs)) x = SOME v ∧
     ALOOKUP (ZIP (prune ps xs,prune ps vs)) x = SOME v
Proof
 Induct >> Cases_on ‘ps’ >> simp [dynamicNames_def,prune_def] >>
 rpt gen_tac >> strip_tac >> gen_tac >>
 Cases_on ‘x=h'’ >> gvs [] >> rw [] >> gvs [ALOOKUP_def,prune_def] >>
 TRY (metis_tac [sub_names] >> NO_TAC) >>
 TRY (Cases_on ‘staticD h’ >> simp [ALOOKUP_def]) >> metis_tac []
QED
Definition fnRow_def:
 fnRow i xs a = rowD (Sym i) (formals xs) (pack (shield F a))
End
Definition beforeName_def:
 beforeName i row ⇔ ∃j vs b. j ≠ i ∧ row = rowD (Sym j) vs b
End
Theorem prefix_plan:
 ∀pre. EVERY (beforeName i) pre ∧ planned rest (enc [Sym i;pats]) h dyn b ⇒
 planned (pre ++ rest) (enc [Sym i;pats]) h dyn b
Proof
 Induct >> simp [beforeName_def] >> rpt strip_tac >> gvs [] >>
 irule planned_later >> simp []
QED
Theorem key_plan:
 EVERY (beforeName i) pre ∧ ALL_DISTINCT xs ∧ LENGTH xs = LENGTH ps ∧
 LIST_REL holds ps vs ∧ higher (dynamicNames xs ps) a ⇒
 planned (pre ++ fnRow i xs a::tail) (enc [Sym i;enc ps]) h
   (formals (prune ps xs)) (pack (shield T a))
Proof
 simp [fnRow_def] >> strip_tac >> irule prefix_plan >> simp [] >>
 irule planned_here >> conj_tac
 >- metis_tac [prune_parameters]
 >> irule compiled >> qexists_tac ‘dynamicNames xs ps’ >> simp [dynamic_slots]
QED
Theorem key_flex:
 ALL_DISTINCT xs ∧ LENGTH xs = LENGTH ps ∧ LIST_REL holds ps vs ∧ higher (dynamicNames xs ps) a ⇒
 flex p q N (ZIP (xs,vs)) (emitK (shield F a))
   (ZIP (prune ps xs,prune ps vs)) (emitK (shield T a))
Proof
 strip_tac >> irule emit_flex >> conj_tac >- metis_tac [by_construction] >>
 simp [agree_def] >> metis_tac [pruned_slot,no_new,scope_higher]
QED

Theorem key_certificate:
 EVERY (beforeName i) pre ∧ ALL_DISTINCT xs ∧ LENGTH xs = LENGTH ps ∧
 LIST_REL holds ps seed ∧ higher (dynamicNames xs ps) a ⇒
 ∃c. justified (pre ++ fnRow i xs a::tail) (enc [Sym i;enc ps]) h
         (formals (prune ps xs)) (pack (shield T a)) c ∧
 (∀z. wcalls [F;F;F;T;T;F] [enc (pre ++ fnRow i xs a::tail);enc [Sym i;enc ps];h] z ⇔
     z = item (enc [Sym i;enc ps]) (formals (prune ps xs)) (pack (shield T a)) c) ∧
 (∀vs p q N. LIST_REL holds ps vs ⇒
   flex p q N (ZIP (xs,vs)) (emitK (shield F a))
     (ZIP (prune ps xs,prune ps vs)) (emitK (shield T a))) ∧
 (∀vs p q ks js f out. LIST_REL holds ps vs ∧ faithful f ∧ LIST_REL (respects f) ks js ⇒
   (replay (rprog f q)
     (λn. evalK (rprog f q) n (renv f (ZIP (prune ps xs,prune ps vs)))
            (re f (emitK (shield T a))) (rwld f initial)) js out ⇔
    ∃os. replay p (λn. evalK p n (ZIP (xs,vs)) (emitK (shield F a)) initial) ks os ∧
     out = logR f os))
Proof
 strip_tac >>
 ‘planned (pre ++ fnRow i xs a::tail) (enc [Sym i;enc ps]) h
     (formals (prune ps xs)) (pack (shield T a))’ by metis_tac [key_plan] >>
 drule exact_row >> strip_tac >> qexists_tac ‘c’ >> ASM_REWRITE_TAC [] >>
 conj_tac >- metis_tac [key_flex] >>
 rpt strip_tac >> irule escaping_sound >> simp [] >>
 qexists_tac ‘λl b r d. F’ >> simp [complete_def,initial_related,key_flex]
QED
open EveryRowTheory TotalityTheory;
Theorem row_unique:
 justified p k h dyn b c ∧ planned p k h params e ⇒ dyn = params ∧ b = e
Proof
 strip_tac >> drule execute_row >> drule exact_row >>
 strip_tac >> strip_tac >> res_tac >> fs [item_def,enc_def]
QED
Definition dynamic_certificate_def:
 dynamic_certificate prog k dyn b ⇔
 ∀pre i xs a tail ps vs.
   prog = pre ++ fnRow i xs a::tail ∧ EVERY (beforeName i) pre ∧
   k = enc [Sym i;enc ps] ∧ ALL_DISTINCT xs ∧ LENGTH xs = LENGTH ps ∧
   LIST_REL holds ps vs ∧ higher (dynamicNames xs ps) a ⇒
   dyn = formals (prune ps xs) ∧ b = pack (shield T a) ∧
   (∀tab. relates tab (shield T a) b) ∧
   (∀(p:functions) (q:functions) N. flex p q N (ZIP (xs,vs)) (emitK (shield F a))
     (ZIP (prune ps xs,prune ps vs)) (emitK (shield T a)))
End
Theorem row_dynamic_certificate:
 justified prog k h dyn b c ⇒ dynamic_certificate prog k dyn b
Proof
 PURE_REWRITE_TAC [dynamic_certificate_def] >> rpt strip_tac >> qpat_x_assum ‘prog = _’ SUBST_ALL_TAC >> qpat_x_assum ‘k = _’ SUBST_ALL_TAC >>
 ‘dyn = formals (prune ps xs) ∧ b = pack (shield T a)’ by metis_tac [row_unique,key_plan] >>
 gvs [] >> TRY (irule link_pack >> qexists_tac ‘dynamicNames xs ps’ >> simp [shield_higher] >> NO_TAC) >>
 metis_tac [key_flex]
QED
Theorem graph_rows:
 wellformed prog sigs ⇒
 ∃f g d out.
 (∀z. wcalls [F;F;F;F;F] [enc prog;s] z ⇔ z = enc [rootKey s;recordsD f g out;certs d out]) ∧
 MEM (rootKey s) (MAP FST out) ∧ ALL_DISTINCT (MAP FST out) ∧
 ∀k h. MEM (k,h) out ⇒
   justified prog k (history prog k h) (f k h) (g k h) (d k h) ∧
   dynamic_certificate prog k (f k h) (g k h)
Proof
 strip_tac >> mp_tac (Q.INST [‘s’|->‘s’,‘p’|->‘prog’,‘sigs’|->‘sigs’] all_sources) >>
 impl_tac >- simp [] >> strip_tac >> qexistsl_tac [‘f’,‘g’,‘d’,‘out’] >>
 ASM_REWRITE_TAC [] >> fs [SUBSET_DEF] >> metis_tac [row_dynamic_certificate]
QED
val _=export_theory();

