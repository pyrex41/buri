open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory
 MachineTheory LinkTheory CoreReadTheory RawTheory KeysTheory SearchTheory
 EffectRowsTheory HeapTheory RetimingTheory FlexRowsTheory DialogTheory
 AutoEscapeTheory DirectCertTheory SurfaceTheory;
val _=new_theory "EscapeTests";
val cons0=REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons));

Definition twoD_def:
 twoD = IfK (Var 113) (Lam 0 (SOME 162) (Var 162)) (Lam 1 (SOME 60) (Var 60))
End
Definition surviving_def:
 surviving i = Lam i (SOME 60) (Var 60)
End
Definition rawTwo_def:
 rawTwo = enc [rootKey (Sym 0);enc [rowD (rootKey (Sym 0))
                     (paramsD [36]) (pack (surviving 0))]]
End
Definition targetTwo_def:
 targetTwo i : functions = [(0,[36],surviving i)]
End
Theorem driver_removes_site:
 calls [F;F;F;F;F] [enc (inputD twoD);Sym 0] rawTwo
Proof
 ‘generated (inputD twoD) (Sym 0) (λk h. []) (λk h. paramsD [36])
   (λk h. pack (surviving 0)) [(rootKey (Sym 0),[])]’ suffices_by
   simp [generated_def,rawTwo_def,recordsD_def,enc_def] >>
 ho_match_mp_tac one_row >>
 simp [inputD_def,twoD_def,surviving_def,pack_def,rootKey_def] >> conj_tac
 >- (ho_match_mp_tac selects_found >> conj_tac
     >- (simp [paramsD_def,enc_def] >> irule (REWRITE_RULE [enc_def] parametersD_static) >>
         simp [parametersD_dynamic,parametersD_empty]) >>
     irule (REWRITE_RULE [enc_def] driving_no) >> conj_tac
     >- (irule drive_lookup >> simp [paramsD_def,enc_def,REWRITE_RULE [enc_def] binding_static]) >>
     irule (REWRITE_RULE [enc_def] driving_lambda) >> irule drive_lookup >> simp [binding_dynamic])
 >> irule scan_compound >> simp [] >> irule cons0 >> simp [scan_atom] >>
 irule cons0 >> simp [scan_nil,scan_atom]
QED
Theorem both_links:
 ∀i. linked rawTwo 0 (targetTwo i)
Proof
 simp [rawTwo_def,targetTwo_def,enc_def] >> gen_tac >> irule link_intro >>
 qexists_tac ‘[(rootKey (Sym 0),0)]’ >> simp [first_key,rowD_def] >>
 irule rowsD_cons >> simp [first_key,rowsD_nil,surviving_def,pack_def] >>
 irule relates_lam >> simp [relates_var]
QED
Theorem ordinal_mismatch:
 FST (entryK (beforeD twoD) 2 [Sym 0;Nil] 2 initial) = OK (Proc 2) ∧
 ∀k. FST (entryK (decodeK (targetTwo 0)) 0 [Nil] k initial) ≠ OK (Proc 2)
Proof
 conj_tac >- EVAL_TAC >> Cases >> simp [entryK_def,decodeK_def,targetTwo_def,
    surviving_def,emitK_def,evalK_def,closeK_def,used_def]
QED
Theorem ordinal_refuted:
 ¬∃C. ∀n. tracks C n
    (λk. entryK (beforeD twoD) 2 [Sym 0;Nil] k initial)
    (λk. entryK (decodeK (targetTwo 0)) 0 [Nil] k initial)
Proof
 strip_tac >> drule finite_witness >> simp [ordinal_mismatch] >>
 disj1_tac >> qexists_tac ‘2’ >>
 simp [ordinal_mismatch] >> metis_tac [status_agrees,ordinal_mismatch]
QED

(* Site indices are ghost metadata. An origin-preserving link uses 1. *)
Theorem stable_link_certificate:
 ∀x. flex (beforeD twoD) (decodeK (targetTwo 1)) (λl a r b. F)
      [(113,Sym 0);(36,x)] twoD [(36,x)] (surviving 1)
Proof
 gen_tac >> simp [twoD_def,surviving_def] >> irule flex_no >>
 simp [leaf_def] >> irule flex_lambda >> simp [captures_def,used_def] >>
 gen_tac >> irule flex_value >> simp [leaf_def]
QED
Theorem stable_link_clients:
 ∀v ks out.
 replay (beforeD twoD) (λk. entryK (beforeD twoD) 2 [Sym 0;v] k initial) ks out ⇔
 replay (decodeK (targetTwo 1)) (λk. entryK (decodeK (targetTwo 1)) 0 [v] k initial) ks out
Proof
 rpt gen_tac >>
 mp_tac (MATCH_MP (GEN_ALL retimed_clients)
    (LIST_CONJ [prove(“complete (beforeD twoD) (decodeK (targetTwo 1)) (λl a r b. F)”,
                     simp [complete_def]),SPEC “v:datum” stable_link_certificate,
                 Q.INST [‘C’|->‘flex (beforeD twoD) (decodeK (targetTwo 1)) (λl a r b. F)’] initial_related])) >>
 simp [targetTwo_def,entryK_def,decodeK_def,emitK_def,surviving_def,beforeD_def]
QED

Definition delayedD_def:
 delayedD = Lam 0 (SOME 162)
    (IfK (Var 113) (Invoke (Var 36) (More (Var 162) (Lit Nil))) (Quoted (Num 0)))
End
Theorem delayed_ok:
 fragment [36] delayedD
Proof
 simp [delayedD_def] >> irule fragment_lam >>
 simp [used_def,erase_def] >> irule fragment_branch >> irule fragment_call >>
 simp [] >> irule fragment_var >> simp []
QED
Theorem delayed_clients = MATCH_MP auto_clients delayed_ok
Theorem delayed_generation = MATCH_MP auto_generated delayed_ok

(* The actual invocation depth differs after returning the lambda. *)
Definition resumed_def:
 resumed p i vs n =
   case entryK p i vs 2 initial of
      (OK f,w) => FST (evalK p n [] (Enter f (Cell Nil Nil)) w)
    | _ => Timeout
End
Theorem depth_witness:
 resumed (beforeD delayedD) 2 [Sym 1;Nil] 4 = Timeout ∧
 resumed (beforeD delayedD) 2 [Sym 1;Nil] 5 =
    resumed (decodeK (afterD delayedD)) 0 [Nil] 4 ∧
 resumed (decodeK (afterD delayedD)) 0 [Nil] 4 ≠ Timeout
Proof EVAL_TAC
QED
val _=export_theory();
