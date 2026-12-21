open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory
 MachineTheory ClockTheory InlineTheory RawTheory KeysTheory SearchTheory
 KeySoundTheory AllKeysTheory SyntaxRowsTheory SymbolicRowsTheory
 RowMachineTheory RecursiveTheory LoopRowsTheory;
val _=new_theory "LoopMachine";
Theorem source_index:
 indexed F loopSource (λi. []) [([],[113;36],loopE)]
Proof
 simp [indexed_def,loopSource_def,ALOOKUP_def,loopE_def] >> rw [] >> gvs [] >>
 irule scoped_branch >> simp [scoped_var] >>
 irule scoped_named >> simp [ALOOKUP_def] >>
 simp [scoped_more,scoped_lit,scoped_var,spine_more,spine_nil] >>
 PURE_REWRITE_TAC [prove(“2 = SUC (SUC 0)”,decide_tac)] >> irule spine_more >> irule spine_more >> simp [spine_nil]
QED
Theorem target_index:
 indexed T (loopIR s) (λi. []) [([],[36],loopD s)]
Proof
 simp [indexed_def,loopIR_def,ALOOKUP_def,loopD_def] >> rw [] >> gvs [] >>
 irule scoped_branch >> simp [scoped_var,scoped_quote] >>
 irule scoped_edge >> simp [ALOOKUP_def,scoped_more,scoped_lit,scoped_var,spine_more,spine_nil] >>
 PURE_REWRITE_TAC [prove(“1 = SUC 0”,decide_tac)] >> irule spine_more >> simp [spine_nil]
QED
(* This proof uses the online generation result and the syntax rules,
   independently of the previous hand proof of loop execution. *)
Theorem recursive_by_syntax:
 ∀s x w obs. completes loopSource 2 [s;x] w obs ⇔
              completes (decodeK (loopIR s)) 0 [x] w obs
Proof
 rpt gen_tac >>
 mp_tac (Q.INST [‘prog’ |-> ‘loopP’,‘s’ |-> ‘s’,‘next’ |-> ‘λk h. [rootKey s]’,
   ‘pars’ |-> ‘λk h. paramsD [36]’,‘body’ |-> ‘λk h. loopB s’,‘out’ |-> ‘[(rootKey s,[])]’,
   ‘src’ |-> ‘λn. []’,‘adr’ |-> ‘λi. []’,‘ix’ |-> ‘λk. 0’,‘tab’ |-> ‘[(rootKey s,0)]’,
   ‘orig’ |-> ‘[([],[113;36],loopE)]’,‘resid’ |-> ‘[([],[36],loopD s)]’,
   ‘p’ |-> ‘loopSource’,‘q’ |-> ‘loopIR s’,‘i’ |-> ‘2’,‘ps’ |-> ‘[quoteD s;Sym 9]’,
   ‘vs’ |-> ‘[s;x]’,‘us’ |-> ‘[113;36]’,‘ts’ |-> ‘[36]’,‘e’ |-> ‘loopE’,‘d’ |-> ‘loopD s’] generated_heap) >>
 simp [loop_generated,loop_table,source_index,target_index,holds_literal,holds_any] >>
 simp [loopSource_def,loopIR_def,loopE_def,loopD_def,rootKey_def,quoteD_def,enc_def,
       ALOOKUP_def,staticD_def,prune_def]
QED
val _=export_theory();
