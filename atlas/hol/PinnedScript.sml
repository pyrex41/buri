open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open ShieldTheory AnchorsTheory LinkTheory CoreReadTheory RawTheory ProducingTheory IssuedTheory DirectCertTheory DerivationsTheory ReadyTheory PrimitivesTheory NoFoldTheory ActiveKeysTheory;
open ShieldDriveTheory WorkProofTheory AgendaTheory ActiveSearchTheory pred_setTheory;
open EmitShieldTheory LiteralTheory EscapingTheory EquivarianceTheory RetimingTheory FlexRowsTheory DialogTheory;
val _=new_theory "Pinned";
Theorem literal_partial:
 ∀z n. evalK p n l (literalK z) w = (Timeout,w) ∨ evalK p n l (literalK z) w = (OK z,w)
Proof
 Induct >> Cases_on ‘n’ >> simp [literalK_def,literal,construct,CONJUNCT1 evalK_def] >> Cases_on ‘n'’ >> simp [spine,CONJUNCT1 evalK_def,nextK_def] >> Cases_on ‘n’ >> simp [spine,CONJUNCT1 evalK_def,nextK_def] >>
 pop_assum (qspec_then ‘n'’ mp_tac) >> pop_assum (qspec_then ‘SUC n'’ mp_tac) >>
 Cases_on ‘n'’ >> rpt strip_tac >> simp [literal,CONJUNCT1 evalK_def,nextK_def,stepK_def,argsK_def]
QED
Theorem static_slot:
 timed C p q n ((i,s)::l) (Var i) r (literalK s)
Proof
 Cases_on ‘n’ >- simp [idle] >>
 rw [timed_def] >> irule tracks_step >>
 ‘∀k. evalK p (SUC k) ((i,s)::l) (Var i) w = (OK s,w)’ by simp [evalK_def] >>
 simp [tracks_def,follows_def] >> conj_tac
 >- (mp_tac (Q.SPEC ‘s’ literal_total) >> strip_tac >>
     qexistsl_tac [‘(OK s,t)’,‘m’] >> simp [agrees_def] >> rpt strip_tac >>
     first_x_assum irule >> decide_tac)
 >> strip_tac >> qexistsl_tac [‘(OK s,w)’,‘0’] >>
 ‘evalK q (SUC n') r (literalK s) t = (OK s,t)’ by metis_tac [literal_partial,pairTheory.FST] >>
 simp [agrees_def]
QED
Definition pinnedBody_def:
 pinnedBody opt a x = Invoke (shield opt (Lam 0 (SOME 113) a)) (More x (Lit Nil))
End
Theorem pinned_drive:
 higher [113;36] a ⇒
 derives F (pack (pinnedBody F a (Var 113))) (paramsD [113;36]) (enc [enc [Sym 8;s];Sym 9])
   h (pack (pinnedBody T a (Quoted s)))
Proof
 strip_tac >>
 ‘higher [36] (Lam 0 (SOME 113) a)’ by simp [higher_lambda] >>
 simp [pinnedBody_def,pack_def] >> irule binary_rule >> simp [] >>
 rpt conj_tac
 >- metis_tac [regular_pack,shield_higher]
 >- simp [regular_def,quoteD_def]
 >- (irule compiled >> qexists_tac ‘[36]’ >> simp [slots_def,paramsD_def,enc_def] >>
     irule binding_skip >> simp [binding_dynamic])
 >> irule derives_variable >> irule wlookup_run >> simp [paramsD_def,enc_def,REWRITE_RULE [enc_def] binding_static]
QED

Definition emptyRel_def:
 emptyRel (l:envK) (a:expr) (r:envK) (b:expr) ⇔ F
End
Theorem pinned_timed:
 higher [113;36] a ⇒
 timed (flex p q emptyRel) p q n [(113,s);(36,x)] (emitK (pinnedBody F a (Var 113)))
                             [(36,x)] (emitK (pinnedBody T a (Quoted s)))
Proof
 strip_tac >>
 ‘complete p q emptyRel’ by simp [complete_def,emptyRel_def] >>
 drule retimed_induction >> strip_tac >>
 Cases_on ‘n’ >- simp [idle] >>
 simp [pinnedBody_def,emitK_def] >> irule timed_invoke >> simp [] >>
 conj_tac
 >- (first_x_assum (qspec_then ‘n'’ strip_assume_tac) >> first_x_assum irule >>
     irule emit_flex >> conj_tac
     >- (irule by_construction >> qexists_tac ‘[36]’ >> simp [higher_lambda]) >>
     simp [agree_def] >> rpt strip_tac >>
     ‘higher [36] (Lam 0 (SOME 113) a)’ by simp [higher_lambda] >>
     ‘MEM v [36]’ by metis_tac [no_new,scope_higher] >> gvs [ALOOKUP_def])
 >> Cases_on ‘n'’ >- simp [idle] >>
 irule timed_pair >> simp [static_slot] >>
 first_x_assum (qspec_then ‘n’ strip_assume_tac) >> first_x_assum irule >>
 irule flex_value >> simp [leaf_def]
QED
Definition pinnedIR_def:
 pinnedIR a s : functions = [(0,[36],pinnedBody T a (Quoted s))]
End
Definition pinnedRow_def:
 pinnedRow a s = rowD (rootKey s) (paramsD [36]) (pack (pinnedBody T a (Quoted s)))
End
Theorem pinned_output:
 higher [113;36] a ⇒ higher [36] (pinnedBody T a (Quoted s))
Proof
 simp [pinnedBody_def] >> strip_tac >> irule higher_invoke >> simp [higher_quote] >>
 irule shield_higher >> simp [higher_lambda]
QED
Theorem pinned_issued:
 higher [113;36] a ⇒
 ∃c. justified (inputD (pinnedBody F a (Var 113))) (rootKey s) (enc [rootKey s])
       (paramsD [36]) (pack (pinnedBody T a (Quoted s))) c ∧
 (∀z. wcalls [F;F;F;F;F] [enc (inputD (pinnedBody F a (Var 113)));s] z ⇔
 z = enc [rootKey s;enc [pinnedRow a s];enc [c]])
Proof
 strip_tac >>
 ‘parametersD (paramsD [113;36]) (enc [enc [Sym 8;s];Sym 9]) (paramsD [36])’ by
 (simp [paramsD_def,enc_def] >> irule (REWRITE_RULE [enc_def] parametersD_static) >>
  simp [parametersD_dynamic,parametersD_empty]) >>
 mp_tac (Q.INST [‘a’|->‘a’,‘s’|->‘s’,‘h’|->‘enc [rootKey s]’] pinned_drive) >>
 simp [] >> disch_then (mp_tac o MATCH_MP synthesize) >>
 disch_then (qspec_then ‘enc [Sym 2]’ strip_assume_tac) >>
 qexists_tac ‘c’ >> conj_tac
 >- (simp [inputD_def] >> PURE_ONCE_REWRITE_TAC [rootKey_def] >> irule justified_here >> fs [rootKey_def]) >>
 ‘wcalls [F;F;F;F;F] [enc (inputD (pinnedBody F a (Var 113)));s]
   (enc [rootKey s;enc [pinnedRow a s];enc [c]])’ by
 (simp [pinnedRow_def,inputD_def] >> irule issue_one >> simp [] >>
  drule replay_valid >> simp [] >> strip_tac >> irule scan_pack >> qexists_tac ‘[36]’ >> simp [pinned_output]) >>
 metis_tac [w_unique_call]
QED
Theorem pinned_link:
 higher [113;36] a ⇒ linked (enc [rootKey s;enc [pinnedRow a s]]) 0 (pinnedIR a s)
Proof
 strip_tac >> simp [pinnedIR_def,pinnedRow_def,enc_def] >>
 irule link_intro >> qexists_tac ‘[(rootKey s,0)]’ >> simp [first_key,rowD_def] >>
 irule rowsD_cons >> simp [rowsD_nil,first_key] >>
 irule link_pack >> qexists_tac ‘[36]’ >> simp [pinned_output]
QED
Theorem pinned_replay:
 higher [113;36] a ⇒
 (replay p (λk. evalK p k [(113,s);(36,x)] (emitK (pinnedBody F a (Var 113))) initial) ks out ⇔
  replay q (λk. evalK q k [(36,x)] (emitK (pinnedBody T a (Quoted s))) initial) ks out)
Proof
 strip_tac >> simp [replay_def] >> ho_match_mp_tac (GEN_ALL replay_step) >>
 qexists_tac ‘flex p q emptyRel’ >> conj_tac
 >- metis_tac [timed_def,initial_related,pinned_timed] >>
 ‘complete p q emptyRel’ by simp [complete_def,emptyRel_def] >>
 metis_tac [retimed_induction,dialogue_sound]
QED
Theorem pinned_clients:
 higher [113;36] a ∧ faithful f ∧ LIST_REL (respects f) ks js ⇒
 (replay (rprog f q)
   (λk. evalK (rprog f q) k (renv f [(36,x)])
     (re f (emitK (pinnedBody T a (Quoted s)))) (rwld f initial)) js out ⇔
  ∃xs. replay p (λk. evalK p k [(113,s);(36,x)] (emitK (pinnedBody F a (Var 113))) initial) ks xs ∧
       out = logR f xs)
Proof
 strip_tac >> simp [eval_re] >>
 ‘∀xs. replay p (λk. evalK p k [(113,s);(36,x)] (emitK (pinnedBody F a (Var 113))) initial) ks xs ⇔
       replay q (λk. evalK q k [(36,x)] (emitK (pinnedBody T a (Quoted s))) initial) ks xs’ by metis_tac [pinned_replay] >>
 simp [] >> ho_match_mp_tac (GEN_ALL replay_re) >> simp []
QED
Theorem pinned_certificate:
 higher [113;36] a ⇒
 ∃c. justified (inputD (pinnedBody F a (Var 113))) (rootKey s) (enc [rootKey s])
       (paramsD [36]) (pack (pinnedBody T a (Quoted s))) c ∧
 (∀z. wcalls [F;F;F;F;F] [enc (inputD (pinnedBody F a (Var 113)));s] z ⇔
 z = enc [rootKey s;enc [pinnedRow a s];enc [c]]) ∧
 linked (enc [rootKey s;enc [pinnedRow a s]]) 0 (pinnedIR a s) ∧
 (∀f ks js x out. faithful f ∧ LIST_REL (respects f) ks js ⇒
 (replay (rprog f (decodeK (pinnedIR a s)))
    (λn. entryK (rprog f (decodeK (pinnedIR a s))) 0 [rd f x] n initial) js out ⇔
  ∃xs. replay (decodeK (beforeD (pinnedBody F a (Var 113))))
    (λn. entryK (decodeK (beforeD (pinnedBody F a (Var 113)))) 2 [s;x] n initial) ks xs ∧ out = logR f xs))
Proof
 strip_tac >> mp_tac (Q.INST [‘s’|->‘s’,‘a’|->‘a’] pinned_issued) >>
 impl_tac >- simp [] >> strip_tac >> qexists_tac ‘c’ >> ASM_REWRITE_TAC [] >>
 conj_tac >- simp [pinned_link] >> rpt strip_tac >>
 mp_tac (Q.INST [‘p’|->‘decodeK (beforeD (pinnedBody F a (Var 113)))’,‘q’|->‘decodeK (pinnedIR a s)’,
   ‘s’|->‘s’,‘a’|->‘a’,‘f’|->‘f’,‘x’|->‘x’,‘ks’|->‘ks’,‘js’|->‘js’,‘out’|->‘out’] pinned_clients) >>
 simp [entryK_def,rprog_def,renv_def,pinnedIR_def,beforeD_def,decodeK_def,ALOOKUP_def,initial_re]
QED
val _=export_theory();

