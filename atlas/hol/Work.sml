Theorem w_skip_work:
 wcalls ^sn [k;ds] (Sym 1) ∧ wcalls ^wk [p;todo;ds] v ⇒
 wcalls ^wk [p;Cell (Cell k (Cell h Nil)) todo;ds] v
Proof
 simp [wcalls_def,yields_def] >> strip_tac >> qexists_tac ‘SUC (b+b')’ >>
 Cases >> execute "work" >> strip_tac >> ‘b ≤ n ∧ b' ≤ n’ by decide_tac >> simp sim
QED
Theorem w_push_work:
 wcalls ^cl [e;Cell k h;todo] more ∧ wcalls ^wk [p;more;Cell (item k ps e c) ds] v ⇒
 wcalls ^psh [p;k;h;todo;ds;item k ps e c] v
Proof simp [item_def,enc_def] >> step "push" 2
QED
Theorem w_room_run:
 ∀p h. wcalls ^rm [enc p;enc h] (truth (LENGTH h < LENGTH p))
Proof
 Induct >> Cases_on ‘h’ >> simp [enc_def,truth_def] >>
 TRY (simp [wcalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute "room" >> NO_TAC) >>
 gen_tac >> first_x_assum (qspec_then ‘t’ mp_tac) >> simp [truth_def] >> step "room" 1
QED
Definition w_recordsD_def:
 (w_recordsD f g d [] = Nil) ∧
 (w_recordsD f g d ((k,h)::ds) = Cell (item k (f k h) (g k h) (d k h)) (w_recordsD f g d ds))
End
Theorem w_seen_run:
 ∀ds. wcalls ^sn [k;w_recordsD f g d ds] (truth (MEM k (MAP FST ds)))
Proof
 Induct >- (simp [w_recordsD_def,truth_def] >> direct "seen") >>
 gen_tac >> PairCases_on ‘h’ >> Cases_on ‘k = h0’ >>
 simp [w_recordsD_def,item_def,enc_def,truth_def] >- direct "seen" >>
 qpat_x_assum ‘wcalls _ _ _’ mp_tac >> simp [truth_def] >> step "seen" 1
QED
Theorem w_collect_run:
 scan F e (next k h) ⇒
 wcalls ^cl [e;Cell k (enc h);tasks todo] (tasks (children next k h ++ todo))
Proof
 strip_tac >> drule w_scan_run >> disch_then (qspecl_then [‘Cell k (enc h)’,‘tasks todo’] mp_tac) >> simp [pushes_tasks,children_def]
QED
open pred_setTheory;
Definition w_local_steps_def:
 w_local_steps p next a f g d ⇔ closed next a ∧
 ∀k h. (k,h) ∈ a ⇒
   wcalls ^sl [enc p;k;if LENGTH h < LENGTH p then Cell k (enc h) else Nil]
        (item k (f k h) (g k h) (d k h)) ∧
   scan F (g k h) (next k h)
End
Theorem w_visit_run:
 w_local_steps p next a f g d ⇒
 ∀todo ds out. visit next todo ds out ⇒ set todo ⊆ a ⇒
 wcalls ^wk [enc p;tasks todo;w_recordsD f g d ds] (w_recordsD f g d out)
Proof
 strip_tac >> ho_match_mp_tac visit_ind >> simp [tasks_def,w_recordsD_def,w_empty_work,INSERT_SUBSET] >>
 rpt strip_tac
 >- (irule w_skip_work >> fs [] >>
     mp_tac (Q.SPEC ‘ds’ (INST_TYPE [alpha |-> “:datum list”] w_seen_run)) >> simp [truth_def]) >>
 ‘set (children next k h ++ todo) ⊆ a’ by
 (fs [w_local_steps_def,closed_def,children_def,SUBSET_DEF,MEM_MAP] >> rw [] >> metis_tac []) >>
 fs [w_local_steps_def] >>
 irule w_expand_work >> conj_tac
 >- (mp_tac (Q.SPEC ‘ds’ (INST_TYPE [alpha |-> “:datum list”] w_seen_run)) >> simp [truth_def]) >>
 qexistsl_tac [‘LENGTH h < LENGTH p’,‘item k (f k h) (g k h) (d k h)’] >>
 first_x_assum (qspecl_then [‘k’,‘h’] mp_tac) >> simp [] >> strip_tac >> simp [w_room_run] >>
 irule w_push_work >> qexists_tac ‘tasks (children next k h ++ todo)’ >> simp [w_recordsD_def] >>
 fs [w_recordsD_def] >> metis_tac [w_collect_run]
QED
Definition certs_def:
 (certs d [] = Nil) ∧ (certs d ((k,h)::ds) = Cell (d k h) (certs d ds))
End
Theorem work_bundle:
 ∀ds. bundle (w_recordsD f g d ds) (recordsD f g ds) (certs d ds)
Proof
 Induct >> simp [w_recordsD_def,recordsD_def,certs_def,bundle_empty] >>
 gen_tac >> PairCases_on ‘h’ >> simp [w_recordsD_def,recordsD_def,certs_def,bundle_add]
QED
Theorem reachable_rows:
 closed next a ⇒ ∀todo ds out. visit next todo ds out ⇒
 set todo ⊆ a ∧ set ds ⊆ a ⇒ set out ⊆ a
Proof
 strip_tac >> ho_match_mp_tac visit_ind >> simp [INSERT_SUBSET] >>
 rpt strip_tac >> first_x_assum irule >> simp [INSERT_SUBSET] >>
 fs [closed_def,children_def,SUBSET_DEF,MEM_MAP] >> rw [] >> metis_tac []
QED
Theorem online_bundle:
 w_local_steps p next a f g d ∧ (rootKey s,[]) ∈ a ∧ frontier_keys p next sigs ⇒
 ∃out. (∀z. wcalls ^mn [enc p;s] z ⇔
           z = enc [rootKey s;recordsD f g out;certs d out]) ∧
 set out ⊆ a ∧ ALL_DISTINCT (MAP FST out) ∧ MEM (rootKey s) (MAP FST out) ∧
 ∀k h. MEM (k,h) out ⇒ set (next k h) ⊆ set (MAP FST out)
Proof
 strip_tac >>
 ‘∃out. visit next [(rootKey s,[])] [] out’ by
 (irule termination >> qexistsl_tac [‘LENGTH p’,‘set (MAP (UNCURRY canonical) sigs)’] >>
  fs [frontier_keys_def] >> metis_tac []) >>
 ‘set out ⊆ a’ by
  (‘closed next a’ by fs [w_local_steps_def] >> drule reachable_rows >> disch_then (qspecl_then [‘[(rootKey s,[])]’,‘[]’,‘out’] mp_tac) >>
   simp [INSERT_SUBSET]) >>
 qexists_tac ‘out’ >> imp_res_tac visit_closed >> fs [INSERT_SUBSET] >>
 ‘wcalls ^mn [enc p;s] (enc [rootKey s;recordsD f g out;certs d out])’ by
 (irule w_main_run >> irule run_start >> qexists_tac ‘w_recordsD f g d out’ >>
  reverse conj_tac >- metis_tac [work_bundle,finish_bundle] >>
  drule w_visit_run >> disch_then (qspecl_then [‘[(rootKey s,[])]’,‘[]’,‘out’] mp_tac) >>
  simp [w_recordsD_def,INSERT_SUBSET,tasks_def,enc_def]) >>
 metis_tac [w_unique_call]
QED
