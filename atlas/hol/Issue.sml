val [cert,fin,bd,pf] = map path ["certify","finish","bodies","proofs"];
Definition item_def:
 item k vs y c = enc [k;vs;y;c]
End
Theorem select_certified:
 parametersD ns ps dyn ∧ emits a ns ps h (enc [f]) y c ⇒
 wcalls ^sl [Cell (rowD f ns a) defs;enc [f;ps];h] (item (enc [f;ps]) dyn y c)
Proof
 strip_tac >>
 ‘wcalls ^cert [enc [f;ps];dyn;Cell y c] (item (enc [f;ps]) dyn y c)’ by
    (simp [item_def] >> direct "certify") >>
 pop_assum mp_tac >> pop_assum mp_tac >> pop_assum (mp_tac o MATCH_MP w_parameter_run) >>
 simp [emits_def,rowD_def,enc_def] >> MATCH_MP_TAC joinImp >>
 MATCH_MP_TAC joinImp >> step "select" 3
QED
Inductive bundle:
[~empty:] bundle Nil Nil Nil
[~add:] bundle ds rs cs ⇒
 bundle (Cell (item k vs y c) ds) (Cell (rowD k vs y) rs) (Cell c cs)
End
Theorem split_bundle:
 ∀ds rs cs. bundle ds rs cs ⇒
 wcalls ^bd [ds] rs ∧ wcalls ^pf [ds] cs
Proof
 ho_match_mp_tac bundle_ind >> simp [item_def,rowD_def,enc_def] >> rpt strip_tac
 >- direct "bodies"
 >- direct "proofs"
 >- (qpat_x_assum ‘wcalls ^bd _ _’ mp_tac >> step "bodies" 1)
 >> pop_assum mp_tac >> step "proofs" 1
QED
Theorem finish_bundle:
 bundle ds rs cs ⇒ wcalls ^fin [key;ds] (enc [key;rs;cs])
Proof disch_then (mp_tac o MATCH_MP split_bundle) >> simp [enc_def] >> step "finish" 2
QED
Theorem finish_exact:
 bundle ds rs cs ⇒
 (wcalls ^fin [key;ds] v ⇔ v = enc [key;rs;cs])
Proof metis_tac [finish_bundle,w_unique_call]
QED
Theorem run_start:
 wcalls ^wk [prog;enc [enc [key;Nil]];Nil] ds ∧
 wcalls ^fin [key;ds] v ⇒ wcalls ^st [prog;key] v
Proof simp [enc_def] >> step "start" 2
QED
Theorem push_terminal:
 scan F y [] ⇒
 wcalls ^psh [prog;key;h;Nil;ds;item key vs y c] (Cell (item key vs y c) ds)
Proof
 disch_then (qspecl_then [‘Cell key h’,‘Nil’] mp_tac o MATCH_MP w_scan_run) >>
 mp_tac (Q.INST [‘p’|->‘prog’,‘ds’|->‘Cell (item key vs y c) ds’] w_empty_work) >>
 simp [pushes_def,item_def,enc_def] >> MATCH_MP_TAC joinImp >> step "push" 2
QED
Theorem issue_one:
 parametersD ns (enc [enc [Sym 8;s];Sym 9]) dyn ∧
 emits a ns (enc [enc [Sym 8;s];Sym 9]) (enc [rootKey s]) (enc [Sym 2]) y c ∧
 scan F y [] ⇒
 wcalls ^mn [enc [rowD (Sym 2) ns a];s]
 (enc [rootKey s;enc [rowD (rootKey s) dyn y];enc [c]])
Proof
 strip_tac >> irule w_main_run >> irule run_start >>
 qexists_tac ‘Cell (item (rootKey s) dyn y c) Nil’ >>
 reverse conj_tac
 >- (simp [enc_def] >> irule (REWRITE_RULE [enc_def] finish_bundle) >>
     irule bundle_add >> irule bundle_empty) >>
 simp [enc_def] >> irule (Q.INST [‘c’|->‘T’] w_expand_work) >>
 simp [truth_def] >> conj_tac >- direct "seen" >> reverse conj_tac >- direct "room" >>
 qexists_tac ‘item (rootKey s) dyn y c’ >> conj_tac
 >- (irule push_terminal >> simp []) >>
 simp [rootKey_def,enc_def] >> irule (REWRITE_RULE [enc_def] select_certified) >> fs [rootKey_def,enc_def]
QED
Definition issued_def:
 issued a = enc [rootKey (Sym 1);enc [rowD (rootKey (Sym 1)) (paramsD [36]) (pack (erase a))];
                 enc [evidence a (enc [Sym 2])]]
End
Theorem main_by_construction:
 fragment [36] a ⇒ wcalls ^mn [enc (inputD a);Sym 1] (issued a)
Proof
 strip_tac >> simp [issued_def,inputD_def] >> irule issue_one >>
 rpt conj_tac
 >- (simp [paramsD_def,enc_def] >> irule (REWRITE_RULE [enc_def] parametersD_static) >>
     simp [parametersD_dynamic,parametersD_empty])
 >- metis_tac [scan_live]
 >> metis_tac [drive_by_construction,start_bound]
QED
Theorem certified_generation:
 fragment [36] a ⇒
 (∀g. wcalls ^mn [enc (inputD a);Sym 1] g ⇔ g = issued a) ∧
 linked (graphD a) 0 (afterD a) ∧
 (∀v ks out.
  replay (beforeD a) (λk. entryK (beforeD a) 2 [Sym 1;v] k initial) ks out ⇔
  replay (decodeK (afterD a)) (λk. entryK (decodeK (afterD a)) 0 [v] k initial) ks out)
Proof
 strip_tac >> conj_tac >- metis_tac [w_unique_call,main_by_construction] >>
 metis_tac [actual_link,auto_clients]
QED
val [br,ch]=map path ["branch","chosen"];
Theorem no_proof:
 emits g ns ps h (Cell (Num 0) p) (enc [Sym 8;Sym 0]) gc ∧
 emits a ns ps h (Cell (Num 2) p) y c ⇒
 emits (enc [Sym 15;g;dead;a]) ns ps h p y (enc [Sym 52;gc;c])
Proof
 simp [emits_def,enc_def] >> strip_tac >>
 ‘wcalls ^br [Cell (enc [Sym 8;Sym 0]) gc;dead;a;ns;ps;h;p] (Cell y (enc [Sym 52;gc;c]))’ by
  (‘wcalls ^ch [Sym 52;gc;Cell y c] (Cell y (enc [Sym 52;gc;c]))’ by direct "chosen" >>
   pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "branch" 2) >>
 pop_assum mp_tac >> qpat_x_assum ‘wcalls _ [g;_;_;_;_] _’ mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Definition survivor_def:
 survivor = Lam 0 (SOME 60) (Var 60)
End
Definition rejected_arm_def:
 rejected_arm dead = IfK (Var 113) dead (Lam 1 (SOME 60) (Var 60))
End
Definition survivor_proof_def:
 survivor_proof = enc [Sym 52;Sym 116;enc [Sym 173;enc [Num 2;Sym 2];Sym 116]]
End
val cons0=REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons));
Theorem survivor_issued:
 wcalls ^mn [enc (inputD (rejected_arm dead));Sym 0]
  (enc [rootKey (Sym 0);enc [rowD (rootKey (Sym 0)) (paramsD [36]) (pack survivor)];
          enc [survivor_proof]])
Proof
 simp [inputD_def] >> irule issue_one >> rpt conj_tac
 >- (simp [paramsD_def,enc_def] >> irule (REWRITE_RULE [enc_def] parametersD_static) >>
     simp [parametersD_dynamic,parametersD_empty])
 >- (simp [survivor_def,pack_def] >> irule scan_compound >> simp [] >>
     irule cons0 >> simp [scan_nil,scan_atom] >> irule cons0 >> simp [scan_nil,scan_atom])
 >> simp [rejected_arm_def,survivor_def,pack_def,survivor_proof_def,enc_def,paramsD_def] >>
 irule (REWRITE_RULE [enc_def] no_proof) >> reverse conj_tac
 >- (irule var_proof >> simp [REWRITE_RULE [enc_def] binding_static]) >>
 irule (REWRITE_RULE [enc_def] lam_proof) >> irule var_proof >> simp [binding_dynamic]
QED
