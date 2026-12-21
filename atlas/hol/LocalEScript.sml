open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory ContractGraphTheory;

val _=new_theory "LocalE";
Datatype:
 contextE = <| srcE : functions; dstE : functions; leftE : envK; rightE : envK;
               staticE : envK; childE : expr -> expr; keyE : datum list; tempE : num |>
End
Datatype:
 historyE = <| obligationsE : rows; targetsE : ((num # datum list) # num) list |>
End
Definition certE_def:
 certE k hist = certB k.srcE k.dstE hist.obligationsE
End
Definition closedE_def:
 closedE k hist ⇔ closedB k.srcE k.dstE hist.obligationsE
End
Definition childOK_def:
 childOK k hist a ⇔ certE k hist k.leftE a k.rightE (k.childE a)
End
Definition specLocalSound_def:
 specLocalSound k hist a b ⇔
 (∀n. timed (certE k hist) k.srcE k.dstE n k.leftE a k.rightE b) ∧
 (∀w t ks out. worlds (certE k hist) w t ⇒
   (replay k.srcE (λm. evalK k.srcE m k.leftE a w) ks out ⇔
    replay k.dstE (λm. evalK k.dstE m k.rightE b t) ks out))
End
Theorem local_timeE:
 closedE k hist ∧ (∀n. timed (certE k hist) k.srcE k.dstE n k.leftE a k.rightE b) ⇒
 specLocalSound k hist a b
Proof
 simp [closedE_def,specLocalSound_def,certE_def] >> rpt strip_tac >>
 simp [replay_def] >> ho_match_mp_tac (GEN_ALL replay_step) >>
 qexists_tac ‘certB k.srcE k.dstE hist.obligationsE’ >>
 metis_tac [timed_def,guardedB,dialogue_sound]
QED
Theorem local_certE:
 closedE k hist ∧ certE k hist k.leftE a k.rightE b ⇒ specLocalSound k hist a b
Proof strip_tac >> irule local_timeE >> fs [closedE_def,certE_def] >> metis_tac [guardedB]
QED
Definition computeE_def:
 computeE opn xs =
 if MEM opn [PerformK;SetK;ValueK;RaiseK] then NONE
 else case FST (stepK opn xs initial) of OK v => SOME v | _ => NONE
End
Theorem compute_okE:
 ∀opn xs w v. computeE opn xs = SOME v ⇒ stepK opn xs w = (OK v,w)
Proof
 ho_match_mp_tac stepK_ind >>
 rw [computeE_def,stepK_def,bad_def,liftK_def] >>
 BasicProvers.every_case_tac >> gvs [headD_def,tailD_def,pairD_def,numberD_def,

 equalD_def,addD_def,subD_def,mulD_def,lessD_def,checked_def,ret_def,fail_def] >>
 TRY (Cases_on ‘a’) >> TRY (Cases_on ‘b’) >>
 simp [headD_def,tailD_def,pairD_def,numberD_def,addD_def,subD_def,mulD_def,lessD_def,ret_def,fail_def,checked_def] >>
 rw [ret_def,fail_def]
QED
Definition coversE_def:
 coversE s l ⇔ ∀i v. ALOOKUP s i = SOME v ⇒ ALOOKUP l i = SOME v
End
Definition probeE_def:
 (probeE s (Lit v) = SOME v) ∧
 (probeE s (Quoted v) = SOME v) ∧
 (probeE s (Var i) = ALOOKUP s i) ∧
 (probeE s (More a b) =
    case (probeE s a,probeE s b) of (SOME x,SOME y) => SOME (Cell x y) | _ => NONE) ∧
 (probeE s (Prim opn a) =
    case probeE s a of SOME x => computeE opn (argsK x) | NONE => NONE) ∧
 (probeE s (IfK g a b) =
    if probeE s g = SOME (Sym 1) then probeE s a else
    if probeE s g = SOME (Sym 0) then probeE s b else NONE) ∧
 (probeE s e = NONE)
End
Theorem probe_pureE:
 ∀e s l v. coversE s l ∧ probeE s e = SOME v ⇒ pure5 l e v
Proof
 Induct >> simp [probeE_def] >> rpt strip_tac >>
 TRY (irule pure5_leaf >> fs [coversE_def,leaf_def] >> res_tac >> simp [] >> NO_TAC) >>
 BasicProvers.every_case_tac >> gvs [] >>
 metis_tac [pure5_pair,pure5_prim,pure5_yes,pure5_no,compute_okE]
QED
val _=export_theory();
