open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
 HeapTheory SurfaceTheory FlexRowsTheory RetimingTheory DialogTheory AutoEscapeTheory
 DirectCertTheory EscapeTestsTheory;

val _=new_theory "Origin";
(* Preorder sites agree with Surface.sites. The empty vector gives a
   comparison form that forgets indices, including at nested lambdas. *)
Definition stamp_def:
 (stamp os (Lam s v b) =
   Lam (case os of [] => 0 | k::ks => k) v (stamp (DROP 1 os) b)) ∧
 (stamp os (IfK g a b) = IfK (stamp os g) (stamp (DROP (LENGTH (sites g)) os) a)
    (stamp (DROP (LENGTH (sites a)) (DROP (LENGTH (sites g)) os)) b)) ∧
 (stamp os (SeqK a b) = SeqK (stamp os a) (stamp (DROP (LENGTH (sites a)) os) b)) ∧
 (stamp os (Named f a) = Named f (stamp os a)) ∧
 (stamp os (Prim f a) = Prim f (stamp os a)) ∧
 (stamp os (Invoke a b) = Invoke (stamp os a) (stamp (DROP (LENGTH (sites a)) os) b)) ∧
 (stamp os (More a b) = More (stamp os a) (stamp (DROP (LENGTH (sites a)) os) b)) ∧
 (stamp os x = x)
End
Theorem count_stamp[simp]:
 ∀e os. LENGTH (sites (stamp os e)) = LENGTH (sites e)
Proof Induct >> simp [stamp_def,sites_def]
QED
Theorem replace_stamp:
 ∀e os ps. stamp os (stamp ps e) = stamp os e
Proof Induct >> simp [stamp_def]
QED
Theorem stamp_back:
 ∀e more. stamp (sites e ++ more) e = e
Proof
 Induct >> PURE_REWRITE_TAC [stamp_def,sites_def,GSYM APPEND_ASSOC,APPEND] >> simp [DROP_APPEND] >> PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >> metis_tac []
QED

Theorem stamp_sites:
 ∀e os. LENGTH (sites e) ≤ LENGTH os ⇒ sites (stamp os e) = TAKE (LENGTH (sites e)) os
Proof
 Induct >> simp [stamp_def,sites_def] >> rpt strip_tac >>
 TRY (Cases_on ‘os’ >> gvs [] >> NO_TAC) >>
 simp [TAKE_SUM,LENGTH_DROP]
QED
Theorem stamp_arity[simp]:
 ∀e os. arity (stamp os e) = arity e
Proof Induct >> simp [stamp_def,arity_def]
QED
Theorem stamp_text:
 ∀e os kl names vars env tail.
  showK kl names vars env tail (stamp os e) = showK kl names vars env tail e
Proof
 Induct >> simp [stamp_def,showK_def] >> Cases >> simp [showK_def]
QED

Definition ordinals_def:
 ordinals e = stamp (GENLIST I (LENGTH (sites e))) e
End
Definition restore_def:
 restore expected decoded =
   if stamp [] decoded = stamp [] expected ∧
      sites decoded = GENLIST I (LENGTH (sites expected))
   then SOME (stamp (sites expected) decoded)
   else NONE
End
Theorem restore_sound:
 restore e d = SOME x ⇒ x = e
Proof
 rw [restore_def] >> fs [] >>
 ‘stamp (sites e) (stamp [] d) = stamp (sites e) (stamp [] e)’ by simp [] >>
 fs [replace_stamp] >> metis_tac [stamp_back,APPEND_NIL]
QED
Theorem restore_total:
 restore e (ordinals e) = SOME e
Proof
 ‘sites (ordinals e) = GENLIST I (LENGTH (sites e))’ by
   simp [ordinals_def,stamp_sites] >>
 ‘stamp (sites e) e = e’ by metis_tac [stamp_back,APPEND_NIL] >>
 simp [restore_def,ordinals_def,replace_stamp,stamp_sites]
QED
Theorem origin_generation:
 fragment [36] a ⇒
 restore (erase a) (ordinals (erase a)) = SOME (erase a) ∧
 (∀d x. restore (erase a) d = SOME x ⇒
  ∀v ks out. replay (beforeD a) (λn. entryK (beforeD a) 2 [Sym 1;v] n initial) ks out ⇔
     replay (decodeK [(0,[36],x)])
       (λn. entryK (decodeK [(0,[36],x)]) 0 [v] n initial) ks out)
Proof
 simp [restore_total] >> rpt strip_tac >> drule restore_sound >>
 strip_tac >> gvs [] >> metis_tac [auto_clients,afterD_def]
QED
Theorem restore_survivor:
 restore (surviving 1) (surviving 0) = SOME (surviving 1)
Proof EVAL_TAC
QED



Theorem generated_ordinals:
 fragment [36] a ⇒
    sites (ordinals (erase a)) = GENLIST I (LENGTH (sites (erase a))) ∧
    (∀names vars. showK T names vars [36] F (ordinals (erase a)) =
                  showK T names vars [36] F (erase a)) ∧
    restore (erase a) (ordinals (erase a)) = SOME (erase a)
Proof
 simp [restore_total] >> simp [ordinals_def,stamp_sites,stamp_text]
QED
Theorem changed_body_rejected:
 restore (surviving 1) (Lam 0 (SOME 60) (Lit Nil)) = NONE
Proof EVAL_TAC
QED
(* An external identity function at handle 0 is captured by the escaped
   procedure. Its argument is observable, so the second call must succeed. *)
Definition outer_call_def:
 outer_call p i vs k =
   let w = SND (closeK 0 (SOME 7) (Var 7) [] initial) in
   case entryK p i vs 2 w of
      (OK f,t) => FST (evalK p k [] (Enter f (Cell (Num 42) Nil)) t)
    | _ => Timeout
End
Theorem successful_reentry:
 outer_call (beforeD delayedD) 2 [Sym 1;Proc 0] 4 = Timeout ∧
 outer_call (beforeD delayedD) 2 [Sym 1;Proc 0] 5 = OK (Num 42) ∧
 outer_call (decodeK (afterD delayedD)) 0 [Proc 0] 4 = OK (Num 42)
Proof EVAL_TAC
QED
val _=export_theory();
