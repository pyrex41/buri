open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory
 MachineTheory ClockTheory InlineTheory RawTheory KeysTheory SearchTheory
 KeySoundTheory AllKeysTheory SyntaxRowsTheory SymbolicRowsTheory;
val _=new_theory "RowMachine";
Theorem values_args:
 ∀d. values d = argsK d
Proof Induct >> simp [argsK_def,values_def]
QED
Theorem operate_prim:
 ∀op xs. operate op xs = primA op xs
Proof
 Cases >> Cases >> simp [operate_def,primA_def] >>
 Cases_on ‘t’ >> simp [operate_def,primA_def] >>
 Cases_on ‘t'’ >> simp [operate_def,primA_def]
QED
Theorem literal_model:
 ∀v. models F (SUC n) p env (literalK v) (ret v)
Proof
 Induct >> simp [literalK_def,leaf] >>
 ‘∀u v x y. models F (SUC n) p env u (ret x) ∧ models F (SUC n) p env v (ret y) ⇒
    models F (SUC n) p env (More u v) (ret (Cell x y))’ by
   (rpt strip_tac >> pop_assum (fn t=>pop_assum (fn h=> mp_tac (MATCH_MP more (CONJ h t)))) >> simp [bind_ret]) >>
 ‘models F (SUC n) p env (More (literalK v) (More (literalK v') (Lit Nil)))
    (ret (Cell v (Cell v' Nil)))’ by (first_assum irule >> simp [] >> first_assum irule >> simp [leaf]) >>
 pop_assum (fn th => mp_tac (MATCH_MP (Q.INST [‘op’ |-> ‘ConsK’] primitive)
   (CONJ th (prove(“ConsK ≠ SetK ∧ ConsK ≠ ValueK”,simp []))))) >>
 simp [bind_ret,argsK_def,primA_def]
QED
Inductive spine:
[~nil:] spine (Lit Nil) 0
[~more:] spine b k ⇒ spine (More a b) (SUC k)
End
Theorem bind_ok:
 ∀a. SND (bind a k) = OK v ⇒ ∃x. SND a = OK x ∧ SND (k x) = OK v
Proof Cases >> Cases_on ‘r’ >> simp [bind_def]
QED
Theorem spine_length:
 ∀e k. spine e k ⇒ ∀v. SND (meaning pathsOf f cb env e) = OK v ⇒ LENGTH (argsK v) = k
Proof
 ho_match_mp_tac spine_ind >> simp [meaning_def,ret_def,argsK_def] >> rpt strip_tac >>
 drule bind_ok >> strip_tac >> pop_assum (strip_assume_tac o MATCH_MP bind_ok o BETA_RULE) >>
 gvs [argsK_def]
QED
Theorem named_model:
 models F (SUC n) p env e (meaning pathsOf f unused env a) ∧
 normal n p i ar (f (pathsOf i)) ∧ spine a ar ⇒
 models F (SUC n) p env (Named i e)
    (bind (meaning pathsOf f unused env a) (λx. f (pathsOf i) (values x) unused))
Proof
 strip_tac >> drule_all named >> simp [values_args] >>
 imp_res_tac spine_length >>
 Cases_on ‘meaning pathsOf f unused env a’ >> Cases_on ‘r’ >> simp [bind_def] >>
 ‘LENGTH (argsK d) = ar’ by metis_tac [spine_length,pairTheory.SND] >> simp []
QED

(* The call checks are syntactic and use the callee's actual arity. *)
Inductive scoped:
[~var:] MEM x us ⇒ scoped lowered (fs:functions) us (Var x)
[~lit:] scoped lowered fs us (Lit v)
[~quote:] scoped lowered fs us (Quoted v)
[~more:] scoped lowered fs us a ∧ scoped lowered fs us b ⇒ scoped lowered fs us (More a b)
[~seq:] scoped lowered fs us a ∧ scoped lowered fs us b ⇒ scoped lowered fs us (SeqK a b)
[~branch:] scoped lowered fs us a ∧ scoped lowered fs us b ∧ scoped lowered fs us c ⇒
 scoped lowered fs us (IfK a b c)
[~prim:] scoped lowered fs us a ∧ op ≠ SetK ∧ op ≠ ValueK ⇒ scoped lowered fs us (Prim op a)
[~named:] scoped lowered fs us a ∧ ALOOKUP fs i = SOME (vs,e) ∧ spine a (LENGTH vs) ⇒
 scoped lowered fs us (Named i a)
[~view:] lowered ∧ scoped lowered fs us a ⇒ scoped lowered fs us (View a)
[~edge:] lowered ∧ scoped lowered fs us a ∧ ALOOKUP fs i = SOME (vs,e) ∧ spine a (LENGTH vs) ⇒
 scoped lowered fs us (Edge i a)
End
Definition code_def:
 code lowered fs = if lowered then decodeK fs else fs
End
Definition term_def:
 term lowered e = if lowered then emitK e else e
End
Theorem code_lookup:
 ∀fs i us e. ALOOKUP fs i = SOME (us,e) ⇒
 ALOOKUP (code lowered fs) i = SOME (us,term lowered e)
Proof
 Cases_on ‘lowered’ >> simp [code_def,term_def,decodeK_def] >>
 Induct >> simp [ALOOKUP_def] >> gen_tac >> PairCases_on ‘h’ >> simp [ALOOKUP_def] >> rw [] >> gvs []
QED
Theorem in_scope:
 ∀us vs. LENGTH vs = LENGTH us ∧ MEM x us ⇒ ∃v. ALOOKUP (ZIP (us,vs)) x = SOME v
Proof Induct >> Cases_on ‘vs’ >> simp [ALOOKUP_def] >> rw [] >> gvs []
QED

Theorem expression_model:
 ∀e. scoped lowered fs us e ⇒
 (∀i vs b. ALOOKUP fs i = SOME (vs,b) ⇒ normal n p i (LENGTH vs) (f (pathsOf i))) ⇒
 ∀xs. LENGTH xs = LENGTH us ⇒
 models F (SUC n) p (ZIP (us,xs)) (term lowered e)
    (meaning pathsOf f unused (ZIP (us,xs)) e)
Proof
 ho_match_mp_tac scoped_ind >> rpt strip_tac >>
 Cases_on ‘lowered’ >> gvs [term_def,emitK_def,meaning_def,leaf,literal_model] >>
 TRY (drule_all in_scope >> strip_tac >> simp [variable] >> NO_TAC) >>
 TRY (irule more >> simp [] >> NO_TAC) >>
 TRY (irule sequence >> simp [] >> NO_TAC) >>
 TRY (irule cond >> simp [] >> NO_TAC) >>
 TRY (simp [values_args,operate_prim] >> irule primitive >> simp [] >> NO_TAC) >>
 irule named_model >> metis_tac []
QED

Definition indexed_def:
 indexed lowered fs (pathsOf:num -> bool list) syntaxBook ⇔
 ∀i us e. ALOOKUP fs i = SOME (us,e) ⇒
   ALOOKUP syntaxBook (pathsOf i) = SOME (us,e) ∧ scoped lowered fs us e
End
Theorem machine_rows:
 indexed lowered fs pathsOf syntaxBook ⇒
 ∀n i us e. ALOOKUP fs i = SOME (us,e) ⇒
 normal n (code lowered fs) i (LENGTH us) (run (executable pathsOf syntaxBook) n (pathsOf i))
Proof
 PURE_REWRITE_TAC [indexed_def] >> strip_tac >> Induct >> rpt strip_tac
 >- (simp [run_def] >> irule normal_zero >> qexistsl_tac [‘term lowered e’,‘us’] >> simp [code_lookup]) >>
 ‘ALOOKUP syntaxBook (pathsOf i) = SOME (us,e) ∧ scoped lowered fs us e’ by metis_tac [] >>
 irule normal_body >> qexistsl_tac [‘term lowered e’,‘us’] >>
 simp [code_lookup,run_def,executable_def] >>
 rpt strip_tac >> irule expression_model >> simp [] >> qexists_tac ‘fs’ >> simp []
QED

Theorem generated_heap:
 generated prog s next pars body out ∧
 checked_table src adr ix tab prog orig resid next pars body out ∧
 indexed F p (λi. src (Sym i)) orig ∧ indexed T q adr resid ∧
 MEM (enc [Sym i;enc ps]) (MAP FST out) ∧ LIST_REL holds ps vs ∧
 ALOOKUP p i = SOME (us,e) ∧ LENGTH us = LENGTH vs ∧
 ALOOKUP q (ix (enc [Sym i;enc ps])) = SOME (ts,d) ∧ LENGTH ts = LENGTH (prune ps vs) ⇒
 ∀w obs. completes p i vs w obs ⇔
          completes (decodeK q) (ix (enc [Sym i;enc ps])) (prune ps vs) w obs
Proof
 strip_tac >>
 ‘∀n. normal n p i (LENGTH vs) (run (executable (λi. src (Sym i)) orig) n (src (Sym i)))’ by
  (qpat_x_assum ‘indexed F _ _ _’ (fn th => mp_tac (MATCH_MP machine_rows th)) >>
   simp [code_def] >> metis_tac []) >>
 ‘∀n. normal n (decodeK q) (ix (enc [Sym i;enc ps])) (LENGTH (prune ps vs))
   (run (executable adr resid) n (adr (ix (enc [Sym i;enc ps]))))’ by
  (qpat_x_assum ‘indexed T _ _ _’ (fn th => mp_tac (MATCH_MP machine_rows th)) >>
   simp [code_def] >> metis_tac []) >>
 drule_all checked_heap >> simp []
QED
val _=export_theory();
