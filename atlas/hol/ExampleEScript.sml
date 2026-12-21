open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory ContractGraphTheory;

open LocalETheory CallETheory ChoiceETheory Dispatch5Theory;
val _=new_theory "ExampleE";
Definition logE_def:
 logE v = Prim PerformK (More (Lit v) (Lit Nil))
End
Definition sampleE_def:
 sampleE = <|srcE:=[(1,[4;5;6],Lit Nil)]; dstE:=[(2,[5;6],Lit Nil)];
 leftE:=[];rightE:=[];staticE:=[];childE:=(λa.a);
 keyE:=[quoteD (Num 7);Sym 9;Sym 9];tempE:=8|>
End
Definition memoE_def:
 memoE = <|obligationsE:=(λl a r b. a=Lit Nil ∧ b=Lit Nil);
 targetsE:=[((1,[quoteD (Num 7);Sym 9;Sym 9]),2)]|>
End
Definition requestE_def:
 requestE x y = Named 1 (spine5 [Lit (Num 7);logE x;logE y])
End
Theorem emitsE:
 certB p q N [] (logE v) [] (logE v)
Proof
 simp [logE_def] >> irule certB_prim >> irule certB_pair >> conj_tac >>
 irule certB_value >> simp [leaf_def]
QED
Theorem emptyE:
 certB p q N l (Lit Nil) r (Lit Nil)
Proof irule certB_value >> simp [leaf_def]
QED
Theorem sample_commonE:
 commonE sampleE memoE 1 [Lit (Num 7);logE x;logE y] [4;5;6] (Lit Nil)
Proof
 simp [commonE_def,closedE_def,memoE_def,sampleE_def,coversE_def,keepE_def,staticD_def,
  ALOOKUP_def,quoteD_def,probeE_def,childOK_def,certE_def,emitsE,closedB_def,emptyE]
QED
Theorem sample_legalE:
 specLegalInline (requestE x y) sampleE memoE ∧ specLegalFold (requestE x y) sampleE memoE
Proof
 PURE_REWRITE_TAC [specLegalInline_def,specLegalFold_def] >> conj_tac >>
 qexistsl_tac [‘1’,‘[Lit (Num 7);logE x;logE y]’,‘[4;5;6]’,‘Lit Nil’] >>
 simp [requestE_def,sample_commonE]
 >- simp [certE_def,sampleE_def,emptyE]
 >> qexistsl_tac [‘2’,‘Lit Nil’] >> simp [sampleE_def,memoE_def,prune_def,staticD_def,quoteD_def]
QED
Theorem sample_soundE:
 specLocalSound sampleE memoE (requestE x y) (specInline (requestE x y) sampleE memoE) ∧
 specLocalSound sampleE memoE (requestE x y) (specFold (requestE x y) sampleE memoE)
Proof metis_tac [sample_legalE,inline_driving_sound,fold_driving_sound]
QED
Theorem sample_eventsE:
 observeK (evalK sampleE.dstE 10 [] (specInline (requestE x y) sampleE memoE) initial) = ([x;y],OK Nil) ∧
 observeK (evalK sampleE.dstE 10 [] (specFold (requestE x y) sampleE memoE) initial) = ([x;y],OK Nil)
Proof
 simp [requestE_def,specInline_def,specFold_def,sampleE_def,memoE_def,forms_spineE,
       packE_def,prune_def,staticD_def,quoteD_def] >> EVAL_TAC
QED
Theorem no_event_omissionE:
 ¬keepE sampleE memoE (quoteD v) (logE x)
Proof simp [keepE_def,sampleE_def,staticD_def,quoteD_def,probeE_def,logE_def,computeE_def]
QED

Theorem missing_targetE:
 ¬specLegalFold (requestE x y) sampleE (memoE with targetsE := [])
Proof simp [specLegalFold_def,ALOOKUP_def]
QED
Theorem wrong_targetE:
 ¬specLegalFold (requestE x y) sampleE
    (memoE with targetsE := [((1,sampleE.keyE),99)])
Proof
 simp [specLegalFold_def,requestE_def,ALOOKUP_def,sampleE_def] >>
 rpt strip_tac >> gvs [ALOOKUP_def]
QED
Theorem branch_eventE:
 specDriveBranch (logE v) (Lit Nil) (Lit Nil) sampleE memoE =
 IfK (logE v) (Lit Nil) (Lit Nil)
Proof simp [specDriveBranch_def,probeE_def,computeE_def,logE_def,sampleE_def]
QED
Theorem repeated_effectE:
 observeK (evalK sampleE.dstE 10 [] (Local 8 (spine5 [logE x;logE x;logE y]) (Lit Nil)) initial)
 ≠ observeK (evalK sampleE.dstE 10 [] (specInline (requestE x y) sampleE memoE) initial)
Proof simp [sample_eventsE] >> EVAL_TAC
QED
val _=export_theory();
