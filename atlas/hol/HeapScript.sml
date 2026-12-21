open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory;
val _ = new_theory "Heap";

Type rows = “:envK -> expr -> envK -> expr -> bool”
Definition opens_def:
  (opens (C:rows) NONE a l b r ⇔ C l a r b) ∧
  (opens C (SOME v) a l b r ⇔ ∀x. C ((v,x)::l) a ((v,x)::r) b)
End
Definition worlds_def:
  worlds C w t ⇔
    w.supply = t.supply ∧ w.events = t.events ∧ w.globals = t.globals ∧
    ∀i. (ALOOKUP w.heap i = NONE ∧ ALOOKUP t.heap i = NONE) ∨
      ∃arg a l b r. ALOOKUP w.heap i = SOME (arg,a,l) ∧
                    ALOOKUP t.heap i = SOME (arg,b,r) ∧ opens C arg a l b r
End
Definition agrees_def:
  agrees C (s,w) (u,t) ⇔ (s:status) = u ∧ worlds C w t
End
Definition sim_def:
  sim C p q n l a r b ⇔ ∀w t. worlds C w t ⇒
     agrees C (evalK p n l a w) (evalK q n r b t)
End
Theorem initial_related:
  worlds C initial initial
Proof simp [worlds_def,initial_def]
QED
Theorem agrees_observe:
  agrees C x y ⇒ observeK x = observeK y
Proof Cases_on ‘x’ >> Cases_on ‘y’ >> simp [agrees_def,worlds_def,observeK_def]
QED
Theorem bind_sim:
  agrees C x y ⇒
  (∀v w t. worlds C w t ⇒ agrees C (f v w) (g v t)) ⇒
  agrees C (nextK x f) (nextK y g)
Proof
  Cases_on ‘x’ >> Cases_on ‘y’ >> simp [agrees_def] >>
  Cases_on ‘q’ >> rw [nextK_def,agrees_def] >> simp [agrees_def]
QED
Theorem equal_result:
  worlds C w t ⇒ agrees C (s,w) (s,t)
Proof simp [agrees_def]
QED
Theorem primitive_sim:
  worlds C w t ⇒ agrees C (stepK opn xs w) (stepK opn xs t)
Proof
  map_every qid_spec_tac [‘t’,‘w’,‘xs’,‘opn’] >>
  ho_match_mp_tac stepK_ind >>
  rw [stepK_def,liftK_def,bad_def,agrees_def,worlds_def] >>
  rpt CASE_TAC >> fs [agrees_def,bad_def,worlds_def]
QED
Definition captures_def:
  captures arg body (l:envK) =
    FILTER (λp. MEM (FST p) (used (Lam 0 arg body))) l
End
Definition allocOK_def:
  allocOK C arg a l b r ⇔
     ((captures arg a l = []) ⇔ (captures arg b r = [])) ∧
     opens C arg a (captures arg a l) b (captures arg b r)
End
Theorem allocate_sim:
  worlds C w t ∧ allocOK C arg a l b r ⇒
  agrees C (closeK k arg a l w) (closeK k arg b r t)
Proof
  simp [allocOK_def,closeK_def,captures_def,used_def,worlds_def,agrees_def] >>
  rpt strip_tac >> gvs [] >> IF_CASES_TAC >> simp [] >> metis_tac []
QED

Definition leaf_def:
  (leaf l (Var x) = SOME (case ALOOKUP l x of SOME v => v | NONE => Sym x)) ∧
  (leaf l (Lit v) = SOME v) ∧ (leaf l (Quoted v) = SOME v) ∧
  (leaf l e = NONE)
End
Theorem leaf_eval:
  leaf l e = SOME x ⇒ evalK p (SUC n) l e w = (OK x,w)
Proof
  Cases_on ‘e’ >> rw [leaf_def,Once evalK_def] >> CASE_TAC >> fs []
QED
Definition cold_def:
  cold q e ⇔ ∀w. evalK q (SUC 0) [] e w = (Timeout,w)
End

(* C contains only the fold points and closure bodies. Each derivation
   between them is finite. Calls can cite C only below a named dispatch. *)
Inductive derives:
[~value:]
  leaf l a = SOME v ∧ leaf r b = SOME v ⇒ derives p q C l a r b
[~pair:]
  derives p q C l a r b ∧ derives p q C l c r d ⇒
  derives p q C l (More a c) r (More b d)
[~prim:]
  derives p q C l a r b ⇒ derives p q C l (Prim k a) r (Prim k b)
[~seq:]
  derives p q C l a r b ∧ derives p q C l c r d ⇒
  derives p q C l (SeqK a c) r (SeqK b d)
[~branch:]
  derives p q C l g r h ∧ derives p q C l a r b ∧ derives p q C l c r d ⇒
  derives p q C l (IfK g a c) r (IfK h b d)
[~localK:]
  derives p q C l a r b ∧ (∀v. derives p q C ((i,v)::l) c ((j,v)::r) d) ⇒
  derives p q C l (Local i a c) r (Local j b d)
[~lambda:]
  allocOK C arg a l b r ⇒ derives p q C l (Lam site arg a) r (Lam site arg b)
[~invoke:]
  derives p q C l a r b ∧ derives p q C l c r d ⇒
  derives p q C l (Invoke a c) r (Invoke b d)
[~handleK:]
  derives p q C l a r b ∧ derives p q C l c r d ⇒
  derives p q C l (Trap a c) r (Trap b d)
[~call:]
  ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
  LENGTH xs = LENGTH ys ∧ derives p q C l args r rest ∧
  (∀vs. LENGTH vs = LENGTH xs ⇒ C (ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
  derives p q C l (Named i args) r (Named j rest)
[~fix:]
  ALOOKUP p i = SOME ([u],a) ∧ ALOOKUP q j = SOME ([],b) ∧
  leaf l x = SOME s ∧ C [(u,s)] a [] b ∧ cold q b ⇒
  derives p q C l (Named i (More x (Lit Nil))) r (Named j (Lit Nil))
End

Definition sealed_def:
  sealed p q C ⇔ ∀l a r b. C l a r b ⇒ derives p q C l a r b
End
Definition enterSim_def:
  enterSim C p q n ⇔ ∀l r f xs. sim C p q n l (Enter f xs) r (Enter f xs)
End

Theorem enter_step:
  (∀l a r b. C l a r b ⇒ sim C p q n l a r b) ∧ enterSim C p q n ⇒
  enterSim C p q (SUC n)
Proof
  PURE_REWRITE_TAC [enterSim_def,sim_def] >> rpt strip_tac >>
  Cases_on ‘f’ >> simp [evalK_def,bad_def,agrees_def] >>
  ‘(ALOOKUP w.heap n' = NONE ∧ ALOOKUP t.heap n' = NONE) ∨
    ∃arg a l b r. ALOOKUP w.heap n' = SOME (arg,a,l) ∧
                  ALOOKUP t.heap n' = SOME (arg,b,r) ∧ opens C arg a l b r’
    by metis_tac [worlds_def] >>
  simp [agrees_def] >> Cases_on ‘arg’ >> Cases_on ‘xs’ >>
  fs [opens_def,bad_def,agrees_def] >>
  rpt IF_CASES_TAC >> simp [] >> TRY (irule bind_sim) >>
  metis_tac []
QED

Theorem dispatch:
  ∀p i xs a. ALOOKUP p i = SOME (xs,a) ⇒
  ∀n l args w. evalK p (SUC n) l (Named i args) w =
  nextK (evalK p n l args w) (λvs h. if LENGTH xs = LENGTH (argsK vs)
     then evalK p n (ZIP (xs,argsK vs)) a h else bad h)
Proof simp [evalK_def]
QED
Theorem spine_eval:
  evalK p (SUC n) l (More a b) w =
    nextK (evalK p n l a w) (λx h. nextK (evalK p n l b h) (λxs t. (OK (Cell x xs),t)))
Proof simp [evalK_def]
QED
Theorem lit_eval:
  evalK p (SUC n) l (Lit v) w = (OK v,w)
Proof simp [evalK_def]
QED
Theorem fixed_step:
  ALOOKUP p i = SOME ([u],a) ∧ ALOOKUP q j = SOME ([],b) ∧
  leaf l x = SOME s ∧ sim C p q n [(u,s)] a [] b ∧ cold q b ⇒
  sim C p q (SUC n) l (Named i (More x (Lit Nil))) r (Named j (Lit Nil))
Proof
  rw [sim_def] >>
  qpat_x_assum ‘ALOOKUP p _ = _’ (mp_tac o MATCH_MP dispatch) >>
  qpat_x_assum ‘ALOOKUP q _ = _’ (mp_tac o MATCH_MP dispatch) >>
  rpt (disch_then assume_tac) >>
  Cases_on ‘n’ >- simp [CONJUNCT1 evalK_def,nextK_def,agrees_def] >>
  Cases_on ‘n'’
  >> drule (GEN_ALL leaf_eval) >> disch_then assume_tac
  >> PURE_ASM_REWRITE_TAC [spine_eval,lit_eval,CONJUNCT1 evalK_def,nextK_def,argsK_def]
  >> fs [cold_def,agrees_def,nextK_def,argsK_def]
QED

Theorem trap_step:
  sim C p q n l a r b ∧ sim C p q n l c r d ∧ enterSim C p q n ⇒
  sim C p q (SUC n) l (Trap a c) r (Trap b d)
Proof
  rw [sim_def,enterSim_def,evalK_def] >>
  ‘agrees C (evalK p n l a w) (evalK q n r b t)’ by metis_tac [] >>
  Cases_on ‘evalK p n l a w’ >> Cases_on ‘evalK q n r b t’ >>
  gvs [agrees_def] >> Cases_on ‘q'’ >> simp [agrees_def] >>
  irule bind_sim >> metis_tac []
QED

Theorem derive_step:
  sealed p q C ∧ enterSim C p q n ∧
  (∀l a r b. derives p q C l a r b ⇒ sim C p q n l a r b) ⇒
  ∀l a r b. derives p q C l a r b ⇒ sim C p q (SUC n) l a r b
Proof
  strip_tac >> rpt gen_tac >> PURE_ONCE_REWRITE_TAC [derives_cases] >>
  strip_tac >> gvs [] 
  >- (rw [sim_def] >> metis_tac [leaf_eval,equal_result])
  >- (rw [sim_def,evalK_def] >> irule bind_sim >> BETA_TAC >> reverse conj_tac
      >- metis_tac [sim_def] >>
      rpt strip_tac >> irule bind_sim >> BETA_TAC >> metis_tac [sim_def,equal_result])
  >- (rw [sim_def,evalK_def] >> irule bind_sim >> BETA_TAC >> metis_tac [sim_def,primitive_sim])
  >- (rw [sim_def,evalK_def] >> irule bind_sim >> BETA_TAC >> metis_tac [sim_def])
  >- (rw [sim_def,evalK_def] >> irule bind_sim >> BETA_TAC >> reverse conj_tac
      >- metis_tac [sim_def] >> rw [bad_def,agrees_def] >> metis_tac [sim_def])
  >- (rw [sim_def,evalK_def] >> irule bind_sim >> BETA_TAC >> metis_tac [sim_def])
  >- (rw [sim_def,evalK_def] >> metis_tac [allocate_sim])
  >- (rw [sim_def,evalK_def] >> irule bind_sim >> BETA_TAC >> reverse conj_tac
      >- metis_tac [sim_def] >> rpt strip_tac >> irule bind_sim >>
      metis_tac [sim_def,enterSim_def])
  >- metis_tac [trap_step]
  >- (rw [sim_def,evalK_def] >> irule bind_sim >> BETA_TAC >> reverse conj_tac
      >- metis_tac [sim_def] >> rw [bad_def,agrees_def] >>
      metis_tac [sealed_def,sim_def])
  >> irule fixed_step >> metis_tac [sealed_def]
QED

Theorem guarded_induction:
  sealed p q C ⇒
  ∀n. (∀l a r b. derives p q C l a r b ⇒ sim C p q n l a r b) ∧
       enterSim C p q n
Proof
  strip_tac >> Induct
  >- simp [sim_def,enterSim_def,evalK_def,agrees_def] >>
  conj_tac >- metis_tac [derive_step] >>
  irule enter_step >> metis_tac [sealed_def]
QED

(* The interface evaluates a function on already evaluated arguments. This
   keeps the client's construction of its argument vector outside the depth
   budget of the callee. Check the actual entry points and their arities. *)
Definition entryK_def:
  entryK p i vs n w =
    case ALOOKUP p i of
      NONE => bad w
    | SOME (params,b) => if LENGTH params = LENGTH vs then
        evalK p n (ZIP (params,vs)) b w else bad w
End
Definition heapAccept_def:
  heapAccept p q i j s C ⇔ sealed p q C ∧
    ∃u v z a b.
      ALOOKUP p i = SOME ([u;v],a) ∧ ALOOKUP q j = SOME ([z],b) ∧
      ∀d. derives p q C [(u,s);(v,d)] a [(z,d)] b
End
Theorem heap_specialization_sound:
  ∀p q i j s C.
  heapAccept p q i j s C ⇒
    ∀n d w t. worlds C w t ⇒
     agrees C (entryK p i [s;d] n w) (entryK q j [d] n t)
Proof
  rw [heapAccept_def,entryK_def] >> simp [] >>
  metis_tac [guarded_induction,sim_def]
QED

(* Each client step can select the function, arguments and budget from all
   earlier observations. This includes re-entering an older heap alias. *)
Type history = “:(datum list # status) list”
Type client = “:history -> num # datum # datum”
Definition interact_def:
  (interact p ([]:client list) past x = (observeK x::past,SND x)) ∧
  (interact p (k::ks) past x =
     let log = observeK x::past;
         cmd = k log
     in interact p ks log (evalK p (FST cmd) [] (Enter (FST (SND cmd)) (SND (SND cmd))) (SND x)))
End
Theorem final_world:
  agrees C x y ⇒ worlds C (SND x) (SND y)
Proof Cases_on ‘x’ >> Cases_on ‘y’ >> simp [agrees_def]
QED
Theorem client_sim:
  sealed p q C ⇒ ∀ks past x y. agrees C x y ⇒
    FST (interact p ks past x) = FST (interact q ks past y) ∧
    worlds C (SND (interact p ks past x)) (SND (interact q ks past y))
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac >>
  ‘observeK x = observeK y’ by metis_tac [agrees_observe] >>
  simp [interact_def] >- metis_tac [final_world] >>
  first_x_assum irule >> metis_tac [guarded_induction,enterSim_def,sim_def,final_world]
QED
Theorem heap_client_sound:
  ∀p q i j s C.
  heapAccept p q i j s C ⇒
    ∀n d ks. FST (interact p ks [] (entryK p i [s;d] n initial)) =
             FST (interact q ks [] (entryK q j [d] n initial))
Proof
  metis_tac [heapAccept_def,heap_specialization_sound,initial_related,client_sim]
QED

Definition heapEquivalent_def:
  heapEquivalent p q i j s ⇔
    ∀n d ks. FST (interact p ks [] (entryK p i [s;d] n initial)) =
             FST (interact q ks [] (entryK q j [d] n initial))
End
Theorem heap_three_projections:
  ∀lang residual li ri config R1 mix compiler mi ci langCode R2 generator gi mixCode R3.
  heapAccept lang residual li ri config R1 ∧
  heapAccept mix compiler mi ci langCode R2 ∧
  heapAccept mix generator mi gi mixCode R3 ⇒
  heapEquivalent lang residual li ri config ∧
  heapEquivalent mix compiler mi ci langCode ∧
  heapEquivalent mix generator mi gi mixCode
Proof
  metis_tac [heapEquivalent_def,heap_client_sound]
QED
Theorem heap_all_observations:
  ∀p q i j s C.
  heapAccept p q i j s C ⇒
  ∀d (obs:(num -> answer) -> 'a).
    obs (λn. observeK (entryK p i [s;d] n initial)) =
    obs (λn. observeK (entryK q j [d] n initial))
Proof
  rpt strip_tac >> AP_TERM_TAC >> simp [FUN_EQ_THM] >>
  metis_tac [heap_specialization_sound,initial_related,agrees_observe]
QED
val _ = export_theory();
