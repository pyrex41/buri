open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open ShieldTheory AnchorsTheory LinkTheory CoreReadTheory RawTheory ProducingTheory IssuedTheory DirectCertTheory DerivationsTheory ReadyTheory PrimitivesTheory NoFoldTheory ActiveKeysTheory;
open ShieldDriveTheory WorkProofTheory AgendaTheory ActiveSearchTheory pred_setTheory;
open FrontTheory LiftedTheory;
val _=new_theory "GuardBoundary";
Definition disappearing_def:
 disappearing = Lam 0 (SOME 60) (Lam 0 (SOME 70)
   (IfK (Quoted (Sym 1)) (Quoted (Sym 1)) (Var 60)))
End
Definition wrapped_def:
 wrapped b = Lam 0 (SOME 60)
   (Invoke (Lam 1 (SOME 60) (Lam 2 (SOME 70) b)) (More (Var 60) (Lit Nil)))
End
Definition lost_def:
 lost = wrapped (IfK (Quoted (Sym 1)) (Quoted (Sym 1)) (Var 60))
End
Definition collapsed_def:
 collapsed = wrapped (Quoted (Sym 1))
End
Theorem old_front:
 sourceD (beforeD disappearing) = SOME (enc (inputD lost))
Proof EVAL_TAC >> simp []
QED
Theorem old_drive:
 derives F (pack lost) ns ps h (pack collapsed)
Proof
 simp [pack_def,lost_def,collapsed_def,wrapped_def] >>
 irule (REWRITE_RULE [enc_def] derives_lambda) >>
 irule binary_rule >> simp [regular_def,plain_def] >> conj_tac
 >- (irule (REWRITE_RULE [enc_def] derives_lambda) >>
     irule (REWRITE_RULE [enc_def] derives_lambda) >>
     irule (REWRITE_RULE [enc_def] derives_yes) >> simp [REWRITE_RULE [enc_def] derives_quote])
 >> irule derives_variable >> irule wlookup_run >> simp [binding_dynamic]
QED
Theorem old_issued:
 ∃c. wcalls [F;F;F;F;F] [enc (inputD lost);s]
   (enc [rootKey s;enc [rowD (rootKey s) (paramsD [36]) (pack collapsed)];enc [c]])
Proof
 ‘higher [] collapsed’ by simp [collapsed_def,wrapped_def,higher_lambda,higher_invoke,higher_var,higher_quote] >>
 mp_tac (MATCH_MP synthesize (Q.INST [‘ns’|->‘paramsD [113;36]’,‘ps’|->‘enc [enc [Sym 8;s];Sym 9]’,‘h’|->‘enc [rootKey s]’] old_drive)) >>
 disch_then (qspec_then ‘enc [Sym 2]’ strip_assume_tac) >>
 qexists_tac ‘c’ >> simp [inputD_def] >> irule issue_one >> rpt conj_tac
 >- (simp [paramsD_def,enc_def] >> irule (REWRITE_RULE [enc_def] parametersD_static) >>
     simp [parametersD_dynamic,parametersD_empty])
 >- metis_tac [scan_pack]
 >> drule replay_valid >> simp []
QED
Theorem old_link:
 linked (enc [rootKey s;enc [rowD (rootKey s) (paramsD [36]) (pack collapsed)]])
        0 [(0,[36],collapsed)]
Proof
 simp [enc_def] >> irule link_intro >> qexists_tac ‘[(rootKey s,0)]’ >> simp [first_key,rowD_def] >>
 irule rowsD_cons >> simp [rowsD_nil,first_key] >>
 irule link_pack >> qexists_tac ‘[]’ >>
 simp [collapsed_def,wrapped_def,higher_lambda,higher_invoke,higher_var,higher_quote]
QED
Definition calls2_def:
 calls2 p i xs =
 let (s,w) = entryK p i xs 24 initial in
 case s of OK v =>
   (let (a,t) = evalK p 12 [] (Enter v (Cell Nil Nil)) w in
    (a,FST (evalK p 12 [] (Enter v (Cell Nil Nil)) t)))
 | _ => (Timeout,Timeout)
End
Theorem old_alias:
 calls2 (decodeK (beforeD lost)) 2 [Sym 1;Nil] = (OK (Proc 1),OK (Proc 3)) ∧
 calls2 (decodeK [(0,[36],collapsed)]) 0 [Nil] = (OK (Proc 4),OK (Proc 4)) ∧
 ¬∃R. bij R ∧ related R (Proc 1) (Proc 4) ∧ related R (Proc 3) (Proc 4)
Proof
 rpt conj_tac >> TRY (EVAL_TAC >> NO_TAC) >> metis_tac [preserves_alias,datum_11,DECIDE “1 ≠ 3:num”]
QED

Definition pads_def:
 (pads 0 e = e) ∧ (pads (SUC n) e = SeqK (Quoted (Num 0)) (pads n e))
End
Theorem protected_family:
 ∀n. higher [] (pads n lost)
Proof
 Induct >> simp [pads_def] >- (simp [lost_def,wrapped_def] >> REPEAT (FIRST [irule higher_lambda,irule higher_invoke,irule higher_yes,irule higher_quote,irule higher_var >> simp [],conj_tac])) >> irule higher_seq >> simp [higher_quote]
QED
Theorem protected_shape:
 shield F lost = wrapped (SeqK (Var 60) (IfK (Quoted (Sym 1)) (Quoted (Sym 1)) (Var 60))) ∧
 shield T lost = wrapped (SeqK (Var 60) (Quoted (Sym 1)))
Proof EVAL_TAC
QED
Theorem nested_test:
 calls2 (decodeK (siteSource 300 (pads 16 lost))) 2 [Sym 1;Nil] = (OK (Proc 1),OK (Proc 3)) ∧
 calls2 (decodeK (siteIR (pads 16 lost))) 1 [Nil] = (OK (Proc 1),OK (Proc 3))
Proof EVAL_TAC
QED
open EscapingTheory DialogTheory FlexRowsTheory;
Theorem lifted_certificate:
 higher [] a ∧ i ≠ 2 ⇒
 ∃j u v.
   (∀z. wcalls [F;F;F;F;F] [enc (siteInput i a);s] z ⇔ z = enc [rootKey s;siteRows i a s j;enc [v;u]]) ∧
   justified (siteInput i a) (rootKey s) (enc [rootKey s]) (paramsD [36]) (dispatch i j) u ∧
   justified (siteInput i a) (siteKey i) (enc [siteKey i;rootKey s]) Nil (pack (shield T a)) v ∧
   linked (enc [rootKey s;siteRows i a s j]) 1 (siteIR a) ∧
   complete (decodeK (siteSource i a)) (decodeK (siteIR a)) (rowsRel a) ∧
   (∀l r. flex (decodeK (siteSource i a)) (decodeK (siteIR a)) (rowsRel a) l
       (Named i (Lit Nil)) r (Named 0 (Lit Nil))) ∧
   (∀f ks js x out. faithful f ∧ LIST_REL (respects f) ks js ⇒
     (replay (rprog f (decodeK (siteIR a)))
       (λn. entryK (rprog f (decodeK (siteIR a))) 1 [rd f x] n initial) js out ⇔
      ∃xs. replay (decodeK (siteSource i a))
       (λn. entryK (decodeK (siteSource i a)) 2 [s;x] n initial) ks xs ∧ out = logR f xs))
Proof
 strip_tac >> mp_tac (Q.INST [‘s’|->‘s’,‘a’|->‘a’,‘i’|->‘i’] site_rows) >>
 impl_tac >- simp [] >> strip_tac >> qexistsl_tac [‘j’,‘u’,‘v’] >>
 ASM_REWRITE_TAC [] >> rpt conj_tac
 >- metis_tac [link_site]
 >- simp [helper_complete]
 >- simp [root_certificate]
 >> rpt strip_tac >> irule site_run >> simp []
QED
val _=export_theory();

