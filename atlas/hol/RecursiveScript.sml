open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory RawTheory
 OrderTheory LinkTheory CoreReadTheory;
val _=new_theory "Recursive";
Definition loopSource_def:
 loopSource : functions = [(2,[113;36],IfK (Var 36) (Var 113)
    (Named 2 (More (Var 113) (More (Var 36) (Lit Nil)))))]
End
Definition loopIR_def:
 loopIR s : functions = [(0,[36],IfK (Var 36) (Quoted s)
    (Edge 0 (More (Var 36) (Lit Nil))))]
End
Definition loopGraph_def:
 loopGraph s = enc [rootKey s;enc [rowD (rootKey s) (enc [Sym 36])
   (enc [Sym 15;Sym 36;enc [Sym 8;s];enc [Sym 39;rootKey s;enc [Sym 36];Sym 72]])]]
End
Theorem generated_loop:
 calls [F;F;F;F;F] [rawCode loopSource;s] (loopGraph s)
Proof
 mp_tac recursive_generation >> simp [loopSource_def,rawCode_def,pack_def,paramsD_def,loopGraph_def,
       rowD_def,enc_def,rootKey_def]
QED
Theorem loop_link:
 linked (loopGraph s) 0 (loopIR s)
Proof
 simp [loopGraph_def,loopIR_def,enc_def,rowD_def,linked_def] >>
 qexists_tac ‘[(rootKey s,0)]’ >> simp [first_key] >>
 irule rowsD_cons >> simp [paramsD_def,first_key,rowsD_nil] >>
 irule relates_cond >> simp [relates_var,relates_quote] >>
 irule relates_edge >> simp [first_key] >> irule relates_more >> simp [relates_var,relates_empty]
QED
Theorem loop_timeout:
 ∀n. goK loopSource 2 [s;Sym 0] n w = (Timeout,w) ∧
     goK (decodeK (loopIR s)) 0 [Sym 0] n w = (Timeout,w)
Proof
ho_match_mp_tac COMPLETE_INDUCTION >> gen_tac >> strip_tac >>
 Cases_on ‘n’ >- EVAL_TAC >>
 Cases_on ‘n'’ >- EVAL_TAC >>
 Cases_on ‘n’ >- EVAL_TAC >>
 Cases_on ‘n'’ >- EVAL_TAC >>
 Cases_on ‘n’ >- EVAL_TAC >> pop_assum (qspec_then ‘SUC(SUC(SUC n'))’ mp_tac) >> impl_tac >- decide_tac >> EVAL_TAC >> simp []
QED
Theorem recursive_equivalence:
 ∀s x n w. goK loopSource 2 [Sym s;x] n w =
     goK (decodeK (loopIR (Sym s))) 0 [x] n w
Proof
 rpt gen_tac >> Cases_on ‘x = Sym 0’ >- simp [loop_timeout] >>
 Cases_on ‘n’ >- EVAL_TAC >> Cases_on ‘n'’ >- EVAL_TAC >>
 EVAL_TAC >> simp []
QED

open DepthTheory LiteralTheory;
Theorem result:
 ∀s x w. x ≠ Sym 0 ⇒ ∃n.
 goK loopSource 2 [s;x] n w = (if x = Sym 1 then (OK s,w) else bad w) ∧
 goK (decodeK (loopIR s)) 0 [x] n w = (if x = Sym 1 then (OK s,w) else bad w)
Proof
 rpt strip_tac >> qspec_then ‘s’ strip_assume_tac literal_total >>
 qexists_tac ‘SUC(SUC m)’ >>
 simp [goK_def,decodeK_def,emitK_def,loopSource_def,loopIR_def,ALOOKUP_def] >>
 simp [Once evalK_def] >>
 simp [Once evalK_def,ALOOKUP_def,nextK_def] >>
 simp [Once evalK_def,ALOOKUP_def] >>
 simp [Once evalK_def] >>
 simp [Once evalK_def,ALOOKUP_def,nextK_def]
QED
Theorem actual_recursive_specialization:
 ∀s. ∃graph ir.
 calls [F;F;F;F;F] [rawCode loopSource;s] graph ∧
 linked graph 0 ir ∧ ordered (decodeK ir) ∧
 ∀x w obs. completes loopSource 2 [s;x] w obs ⇔
           completes (decodeK ir) 0 [x] w obs
Proof
 gen_tac >> qexistsl_tac [‘loopGraph s’,‘loopIR s’] >>
 simp [generated_loop,loop_link] >> conj_tac >- (‘locations (literalK s) = []’ by (Induct_on ‘s’ >> simp [locations_def,literalK_def]) >> EVAL_TAC >> simp []) >>
 rpt gen_tac >> Cases_on ‘x = Sym 0’ >- simp [loop_timeout,completes_def] >>
 mp_tac (Q.SPECL [‘s’,‘x’,‘w’] result) >> simp [] >> strip_tac >>
 ‘FST (goK loopSource 2 [s;x] n w) ≠ Timeout ∧
  FST (goK (decodeK (loopIR s)) 0 [x] n w) ≠ Timeout’ by
   (Cases_on ‘x = Sym 1’ >> simp [bad_def]) >>
 pop_assum (fn a=>pop_assum (fn b=>
   PURE_REWRITE_TAC [MATCH_MP deterministic a,MATCH_MP deterministic b])) >> simp []
QED
val _=export_theory();

