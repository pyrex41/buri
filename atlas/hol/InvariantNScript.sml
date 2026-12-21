open AllocationDataTheory;
open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory Gap5Theory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
open ColumnsETheory;
open VectorHTheory GatherITheory InvertTheory LexicalTheory ScopeETheory DriveETheory Work5Theory RulesETheory TotalETheory IssuedTheory;
open TreeHTheory;
open InductHTheory ForwardHTheory ScopeHTheory BlockHTheory;
open DriverJTheory ContextualJTheory;
open TablesJTheory;
open ContextHTheory ColumnsJTheory CoverageJTheory;
open LocalJTheory AutoEscapeTheory FreshJTheory;
open ProjectKTheory ScopeKTheory RejectKTheory RejectHTheory WitnessJTheory;
open BoundsKTheory ColumnsKTheory ContextualKTheory DriverKTheory CaptureJTheory LocalETheory;
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open PolicyLTheory LinksLTheory; open BoundaryLTheory AgendaTheory pred_setTheory NamesMTheory WalkMTheory ValidMTheory AccumMTheory SlotsMTheory; val _=new_theory "InvariantN";
(* Final labels are a ghost parameter. Only completed keys owe alignment.
   References to a pending key are tracked by specInv. *)
Definition rowN_def:
 rowN p key h = (key,formF p key h,bodyF p key h,proofF p key h)
End
Definition justifiedN_def:
 justifiedN p k checks key h ⇔
 ∀P. MEM (rowN p key h,P) checks ⇒ alignedK k (rowN p key h,P)
End
Definition DriverInvariant_def:
 DriverInvariant p s k checks (todo,done) ⇔ specInv p s (todo,done) ∧
 EVERY (UNCURRY (justifiedN p k checks)) done
End
Definition fundamentalN_def:
 fundamentalN p s k checks ⇔
 ∀key h todo done. DriverInvariant p s k checks ((key,h)::todo,done) ∧
 ¬MEM key (MAP FST done) ⇒ justifiedN p k checks key h
End
Theorem initialN:
 specWF p ⇒ DriverInvariant p s k checks (specStart p s)
Proof
 strip_tac >> drule worklist_preserves_invariant >> simp [DriverInvariant_def,specStart_def]
QED
Theorem preserveN:
 specWF p ∧ fundamentalN p s k checks ⇒
 ∀a b. DriverInvariant p s k checks a ∧ specStep p a b ⇒ DriverInvariant p s k checks b
Proof
 strip_tac >> drule worklist_preserves_invariant >> strip_tac >>
 rpt gen_tac >> strip_tac >>
 qpat_x_assum ‘specStep _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [specStep_cases]) >>
 gvs [fundamentalN_def,DriverInvariant_def] >> metis_tac [specStep_skip,specStep_expand]
QED
Theorem walkN:
 ∀todo done out. visit next todo done out ⇒
 ∀(p:datum) s k checks. next=nextF p ∧ specWF p ∧ fundamentalN p s k checks ∧
 DriverInvariant p s k checks (todo,done) ⇒ DriverInvariant p s k checks ([],out)
Proof
 ho_match_mp_tac visit_ind >> rpt strip_tac >> gvs [] >>
 metis_tac [preserveN,specStep_skip,specStep_expand]
QED
Theorem traverseN:
 specWF p ∧ fundamentalN p s k checks ⇒
 ∀todo done out. visit (nextF p) todo done out ⇒
 DriverInvariant p s k checks (todo,done) ⇒ DriverInvariant p s k checks ([],out)
Proof
 metis_tac [walkN]
QED
Theorem extractN:
 DriverInvariant p s k checks ([],out) ∧ MAP FST checks=tuplesF p out ⇒
 EVERY (alignedK k) checks
Proof
 simp [DriverInvariant_def,EVERY_MEM,tuplesF_def] >> rpt strip_tac >>
 ‘MEM (FST e) (tuplesF p out)’ by metis_tac [MEM_MAP,tuplesF_def] >>
 qpat_x_assum ‘MEM (FST _) _’ mp_tac >> simp [tuplesF_def,MEM_MAP] >> strip_tac >>
 PairCases_on ‘y’ >> PairCases_on ‘e’ >> gvs [] >>
 res_tac >> fs [justifiedN_def,rowN_def] >> metis_tac []
QED
Theorem frontierN:
 specWF p ∧ specOnline p s k.rawH k.whyH ∧ zipG k.rawH k.whyH=SOME (MAP FST checks) ⇒
 (fundamentalN p s k checks ⇔ EVERY (alignedK k) checks)
Proof
 strip_tac >> reverse eq_tac
 >- (simp [fundamentalN_def,justifiedN_def,EVERY_MEM] >> metis_tac []) >>
 strip_tac >> mp_tac (Q.INST [‘s’|->‘s’] bundleF) >> simp [] >> strip_tac >>
 ‘DriverInvariant p s k checks ([(rootKey s,[])],[])’ by metis_tac [specStart_def,initialN] >>
 ‘DriverInvariant p s k checks ([],out)’ by metis_tac [traverseN] >>
 ‘MAP FST checks=tuplesF p out’ by metis_tac [tuplesF,zip_exactG,optionTheory.SOME_11] >>
 metis_tac [extractN]
QED
Theorem closeN:
 specWF p ∧ specOnline p s k.rawH k.whyH ∧ zipG k.rawH k.whyH=SOME (MAP FST checks) ∧
 EVERY (issuedK k p) checks ∧ fundamentalN p s k checks ⇒
 closedBound k.srcH k.dstH (netH k) ∧ specUniqueTargets k.rawH k.whyH ∧
 specSitesResolved p k.rawH k.whyH ∧ specEntry p s k.rawH k.whyH
Proof metis_tac [frontierN,graphK,structural_graphF]
QED
Theorem blockedN:
 shapesL f g shared s site (Lam j (SOME 57) (Lit s)) ⇒
 let k=linkedL f g shared s in
 specWF (sourceL shared) ∧ specOnline (sourceL shared) s k.rawH k.whyH ∧
 ¬closedBound k.srcH k.dstH (netH k) ∧
 ∃checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedK k (sourceL shared)) checks ∧
 ¬fundamentalN (sourceL shared) s k checks
Proof strip_tac >> BETA_TAC >> drule noAlignmentL >> simp [] >> metis_tac [closeN]
QED
Theorem rejectPolicyN:
 sh ≠ fr ⇒ ¬checkedM sh fr F (enc [Sym 167;sh;Sym 57;Sym 113])
Proof
 strip_tac >> PURE_ONCE_REWRITE_TAC [checkedM_cases] >>
 simp [closureM_def,enc_def,occursM_def] >> metis_tac []
QED
Theorem pruneUsesN:
 ∀qs bs j. MEM j (used (spine5 (prune qs bs))) ⇒ MEM j (used (spine5 bs))
Proof
 Induct >> Cases_on ‘bs’ >> simp [prune_def,spine5_def,used_def] >>
 rpt gen_tac >> Cases_on ‘staticD h'’ >> simp [prune_def,spine5_def,used_def] >> metis_tac []
QED
Theorem noNewUsesN:
 ∀xs ps m y a b P. lowerK k xs ps m y a b P ⇒ ∀j. MEM j (used b) ⇒ MEM j (used a)
Proof
 ho_match_mp_tac (Q.SPEC ‘k’ lowerK_ind) >> rpt conj_tac >>
 rpt gen_tac >> TRY (Cases_on ‘pick’) >> simp [used_def,MEM_FILTER] >>
 rpt strip_tac >> fs [emitVarJ_def,opwireK_def] >> gvs [used_def] >> metis_tac [pruneUsesN]
QED
Theorem sharedBodyN:
 lowerK k (i::xs) (Sym 9::ps) F y a b P ∧ used (Lam site (SOME i) a)=[] ⇒
 used (Lam site (SOME i) b)=[] ∧
 lowerK k xs ps F (enc [Sym 167;hdr;Sym i;y]) (Lam site (SOME i) a) (Lam site (SOME i) b) (absJ (Sym i) P)
Proof
 strip_tac >>
 ‘used (Lam site (SOME i) b)=[]’ suffices_by metis_tac [lowerK_shared] >>
 drule noNewUsesN >> fs [used_def] >> strip_tac >>
 Cases_on ‘FILTER (λy. y ≠ i) (used b)’ >> simp [] >>
 ‘MEM h (FILTER (λy. y ≠ i) (used b))’ by metis_tac [MEM] >>
 ‘¬MEM h (FILTER (λy. y ≠ i) (used a))’ by metis_tac [MEM] >>
 fs [MEM_FILTER] >> metis_tac []
QED
Theorem sharedFromScanN:
 surfaceM F e (Lam site (SOME i) a) ∧ withinM xs (Lam site (SOME i) a) ∧
 ¬capturesM xs e ∧ lowerK k (i::xs) (Sym 9::ps) F y a b P ⇒
 lowerK k xs ps F (enc [Sym 167;hdr;Sym i;y]) (Lam site (SOME i) a) (Lam site (SOME i) b) (absJ (Sym i) P)
Proof metis_tac [closedUsedM,sharedBodyN]
QED
Theorem impossibleImageN:
 acceptedM p ∧ distinctM site ∧ sh ≠ fr ⇒
 tableI (emitM site (MAP FST p) sh fr p 0 []) ≠ sourceL sh
Proof
 strip_tac >> mp_tac (Q.INST [‘sh’|->‘sh’,‘fr’|->‘fr’] emittedAllocationM) >>
 Cases_on ‘emitM site (MAP FST p) sh fr p 0 []’ >> simp [sourceL_def,tableI_def] >>
 PairCases_on ‘h’ >> Cases_on ‘t’ >> simp [tableI_def,rowD_def,enc_def,rowM_def] >>
 TRY (PairCases_on ‘h’ >> simp [tableI_def]) >> metis_tac [rejectPolicyN,enc_def]
QED
Theorem refuteRaw27N:
 shapesL f g shared s site (Lam j (SOME 57) (Lit s)) ⇒
 ¬(∀p x r d. specWF p ∧ specOnline p x r d ⇒
   let k=linkJ f g p r d in closedBound k.srcH k.dstH (netH k) ∧
   specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p x r d)
Proof
 strip_tac >> drule blockedN >> simp [linkedL_def,linkJ_def] >> metis_tac []
QED
Definition counterN_def:
 counterN x y = SeqK (Prim PerformK (More (Var y) (Lit Nil)))
                     (Prim AddK (More x (More (Var y) (Lit Nil))))
End
Definition syntaxN_def:
 syntaxN x y = enc [Sym 134;enc [Sym 43;Sym y];enc [Sym 29;x;Sym y]]
End
open HolKernel Parse boolLib bossLib SpecializeTheory GenerateTheory;
val _ = computeLib.upd_compset intReduce.add_int_compset;
fun decomp t = let val (h,args)=strip_comb t in (fst(dest_const h),args) end;
fun lines f =
 let val inp=TextIO.openIn f
     fun loop acc = case TextIO.inputLine inp of NONE => rev acc | SOME s=>loop(s::acc)
 in loop [] before TextIO.closeIn inp end;
open HolKernel Parse boolLib bossLib listTheory integerTheory SpecializeTheory
 MachineTheory ClockTheory InlineTheory GenerateTheory AtlasReplayTheory BridgeTheory;
fun MP th a=Thm.MP th a handle ex=>(Globals.max_print_depth:=12;print_thm th; print "\n"; print_thm a;raise ex);
val n = “clock:num”;
val outvar = “v:datum”;
val xvar = “x:datum”;
val yvar = “y:datum”;
val prog = “onlineV3”;
val data = fn xs=>listSyntax.mk_list(xs,“:datum”);
val elts = fst o listSyntax.dest_list;
val valof = rand o concl;
fun pathInfo s = case String.tokens Char.isSpace s of
   [label,path,arity] => (label,Parse.typedTerm [QUOTE path] “:bool list”,valOf(Int.fromString arity))
 | _ => raise Fail "malformed path";
val paths = map pathInfo (lines "apaths");
val forks = [prove(“forkD l r f (T::bs) = r f bs”,simp [forkD_def]),prove(“forkD l r f (F::bs) = l f bs”,simp [forkD_def])];
fun lookup def t =
  let val (_,args) = strip_comb t
      val th = foldl (fn (a,th) => AP_THM th a) def args
      fun reduce t = if is_comb t andalso is_abs(rator t) then BETA_CONV t
                     else (FIRST_CONV (map REWR_CONV forks) ORELSEC RATOR_CONV reduce) t
  in CONV_RULE (RAND_CONV (REPEATC reduce)) th end;
fun normal t =
 let val step = PURE_REWRITE_CONV [bind_assoc,bind_ret,HD,TL] THENC DEPTH_CONV BETA_CONV
 in QCONV (REPEATC (CHANGED_CONV step)) t end;
fun under t = mk_abs(n,t);
fun unfoldEq (label,ix,ar) =
 let val xs=List.tabulate(ar,fn i=>mk_var("arg"^Int.toString i,“:datum”))
     val av=data xs
     val c=“run ^prog (SUC ^n) ^ix ^av unused”
     val eq=PURE_REWRITE_CONV [CONJUNCT2 run_def] c
     val th=CONV_RULE (RAND_CONV normal) (TRANS eq (lookup onlineV3_def (rhs(concl eq))))
     val body=rhs(concl th)
 in (label,ix,xs,body,th) end;
open RawTheory MeasureTheory arithmeticTheory;
val rules=map unfoldEq paths;
fun entry name=valOf(List.find(fn (s,_,_,_,_)=>s=name) rules);
fun path label= #2(entry label);
fun eqn label= #5(entry label);
val [sp,mg,cp,ge,ac,ag,ins,mt,wh,em,wt,gr,ga,dec,wi,fo,act,kn,en] =
 map path ["split","msg","couple","generalize","accept","agree","instance","matches","whistle","embed","weight","growing","embeds","decide","widen","fold","actuals","known","enter"];
val sim=[headD_def,tailD_def,pairD_def,numberD_def,bind_ret,equalD_def,truth_def,branch_def,enc_def];
fun execute name=simp(eqn name::sim);
fun direct name=simp [acalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute name;
fun step name num =
 let val vs=List.tabulate(num,fn j=>mk_var("b"^String.implode(List.tabulate(j,fn _=> #"'")),“:num”))
     val bound=foldl (fn (x,t)=>“^x + ^t”) “0:num” vs
     val le=list_mk_conj(map(fn x=>“^x ≤ (fuel:num)”) vs)
 in simp [acalls_def,yields_def] >> strip_tac >> EXISTS_TAC “SUC ^bound” >>
    Cases >- simp [] >> rename1 ‘_ ≤ SUC fuel’ >> execute name >> strip_tac >> (SUBGOAL_THEN le STRIP_ASSUME_TAC >- decide_tac) >> simp sim end;
val [wk,psh,sn,rm,sl,cl,st,mn,hl,ent,fl,ac,kn] =
 map path ["work","push","seen","room","select","collect","start","main","holes","enter","fold","actuals","known"];
val joinImp = prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
val [pa,dr] = map path ["params","drive"];
val ga = path "gather";

open ActiveSearchTheory pred_setTheory;
val [ab,ef,cp0,ar,ct]=map path ["abstraction","effect-proof","call-proof","args","certify"];

val equations=map #5 rules;
val fuel=funpow 120 numSyntax.mk_suc “n:num”;
val branch_rules = [prove(“branch (Sym 1) a b = a”,simp [branch_def]),
                    prove(“branch (Sym 0) a b = b”,simp [branch_def])];
val reduce5 = FIRST_CONV (map REWR_CONV (branch_rules @
  [bind_ret,HD,TL] @ List.concat(map CONJUNCTS [headD_def,tailD_def,pairD_def,numberD_def]) @ equations));
fun driveconv cut t =
 let val (h,args)=strip_comb t
     val lab=if is_const h then fst(dest_const h) else ""
 in if lab="ret" then ALL_CONV t
    else if lab="bind" then (LAND_CONV (driveconv cut) THENC REWR_CONV bind_ret THENC BETA_CONV THENC (driveconv cut)) t
    else if lab="equalD" then SIMP_CONV (srw_ss()) [equalD_def,truth_def] t
    else if mem lab ["lessD","addD","subD","mulD"] then SIMP_CONV (srw_ss()) [lessD_def,addD_def,subD_def,mulD_def,checked_def,fits_def,truth_def] t
    else ((BETA_CONV ORELSEC cut ORELSEC reduce5) THENC (driveconv cut)) t
 end;
val vr=path "variable";
Theorem plusN:
 acalls [F;T;T;T;F;T] [Sym 29;enc [quoteD s;Sym y]] (enc [Sym 29;quoteD s;Sym y])
Proof
 simp [acalls_def,quoteD_def,enc_def] >> MATCH_MP_TAC clockF >> BETA_TAC >> gen_tac >>
 CONV_TAC (LAND_CONV (driveconv NO_CONV)) >> REFL_TAC
QED
Theorem varsN:
 x ≠ y ⇒
 acalls [F;T;F;T;F;T] [Sym y;formalsE [y;x];enc [Sym 9;quoteD s]] (Sym y) ∧
 acalls [F;T;F;T;F;T] [Sym x;formalsE [y;x];enc [Sym 9;quoteD s]] (quoteD s)
Proof
 strip_tac >> conj_tac >> irule RulesETheory.alookup_run >>
 simp [formalsE_def,enc_def,quoteD_def, binding_dynamic] >> irule binding_skip >> simp [REWRITE_RULE [enc_def] binding_static]
QED
val resolveN = ASSUM_LIST (fn ths =>
 let val calls=filter (can (match_term “acalls aa bb cc”) o concl) ths
     fun pair a b=if aconv (rator(concl a)) (rator(concl b)) andalso is_var(rand(concl a)) andalso not(is_var(rand(concl b))) then
          [MATCH_MP (GEN_ALL Work5Theory.w_unique_call) (CONJ a b)] else []
 in MAP_EVERY assume_tac (List.concat (map (fn a=>List.concat(map (pair a) calls)) calls)) end) >> gvs [];
Definition joinN_def:
 joinN P Q = (λ(l:envK) (r:envK) (a:expr) (b:expr). ∃u v f g. a=More u v ∧ b=More f g ∧ P l r u f ∧ Q l r v g)
End
Definition effN_def:
 effN P = (λ(l:envK) (r:envK) (a:expr) (b:expr). ∃u v. a=Prim PerformK (More u (Lit Nil)) ∧ b=Prim PerformK (More v (Lit Nil)) ∧ P l r u v)
End
val packN=PURE_REWRITE_RULE [GSYM joinN_def,GSYM effN_def];
Theorem counterN:
 x ≠ y ∧ distinctM name ∧
 proofK k F (enc [Sym 167;fr;Sym y;syntaxN (Sym x) y])
 (formalsE [x]) (enc [quoteD s]) h path
 (enc [Sym 167;hdr;Sym y;syntaxN (quoteD s) y]) c P ⇒
 lowerK k [x] [quoteD s] F (enc [Sym 167;hdr;Sym y;syntaxN (quoteD s) y])
 (Lam site (SOME y) (counterN (Var x) y))
 (slotM (markerM name [y]) site y (counterN (Lit s) y)) P
Proof
 strip_tac >> fs [syntaxN_def,enc_def] >>
 rpt (qpat_x_assum ‘proofK _ _ _ _ _ _ _ _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [enc_def] o ONCE_REWRITE_RULE [packN proofK_cases]) >> gvs []) >>
 drule varsN >> disch_then (qspec_then ‘s’ strip_assume_tac) >> fs [enc_def,formalsE_def] >>
 mp_tac (Q.INST [‘s’|->‘s’,‘y’|->‘y’] plusN) >> simp [enc_def] >> strip_tac >>
 resolveN >> resolveN >> simp [slotM_def,counterN_def] >>
 irule (REWRITE_RULE [enc_def] (Q.INST [‘capId’|->‘x’] (SPEC_ALL lowerK_fresh))) >>
 drule markerM_fresh >> disch_then (qspec_then ‘[y]’ mp_tac) >> simp [used_def] >>
 strip_tac >> simp [] >> irule lowerK_op >> simp [opformK_def] >>
 qexistsl_tac [‘More (Prim PerformK (More (Var y) (Lit Nil))) (More (Prim AddK (More (Var x) (More (Var y) (Lit Nil)))) (Lit Nil))’,
 ‘More (Prim PerformK (More (Var y) (Lit Nil))) (More (Prim AddK (More (Lit s) (More (Var y) (Lit Nil)))) (Lit Nil))’,
 ‘enc [enc [Sym 43;Sym y];enc [Sym 29;quoteD s;Sym y]]’] >>
 simp [opwireK_def,enc_def] >>
 irule (packN lowerK_cons) >> conj_tac >- (irule (REWRITE_RULE [enc_def] (packN lowerK_perform)) >> irule lowerK_var >> simp [emitVarJ_def,formalsE_def,enc_def]) >>
 irule (packN lowerK_cons) >> simp [lowerK_nil] >>
 irule lowerK_op >> simp [opformK_def] >>
 qexistsl_tac [‘More (Var x) (More (Var y) (Lit Nil))’,‘More (Lit s) (More (Var y) (Lit Nil))’,‘enc [quoteD s;Sym y]’] >>
 simp [opwireK_def,enc_def] >> irule (packN lowerK_cons) >> conj_tac
 >- (irule lowerK_var >> simp [emitVarJ_def,formalsE_def,enc_def]) >>
 irule (packN lowerK_cons) >> simp [lowerK_nil] >> irule lowerK_var >> simp [emitVarJ_def,formalsE_def,enc_def]
QED
Theorem thenN:
 acalls [F;T;T;T;F;T] [Sym 134;enc [enc [Sym 43;Sym y];enc [Sym 29;quoteD s;Sym y]]]
 (syntaxN (quoteD s) y)
Proof
 simp [acalls_def,syntaxN_def,quoteD_def,enc_def] >> MATCH_MP_TAC clockF >> BETA_TAC >> gen_tac >>
 CONV_TAC (LAND_CONV (driveconv NO_CONV)) >> REFL_TAC
QED
Theorem generatedShapeN:
 x ≠ y ∧ proofK k F (enc [Sym 167;fr;Sym y;syntaxN (Sym x) y])
 (formalsE [x]) (enc [quoteD s]) h path r c P ⇒
 r=enc [Sym 167;quoteD (enc [fr;path]);Sym y;syntaxN (quoteD s) y]
Proof
 strip_tac >> fs [syntaxN_def,enc_def] >>
 rpt (qpat_x_assum ‘proofK _ _ _ _ _ _ _ _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [enc_def] o ONCE_REWRITE_RULE [packN proofK_cases]) >> gvs []) >>
 drule varsN >> disch_then (qspec_then ‘s’ strip_assume_tac) >> fs [enc_def,formalsE_def] >>
 mp_tac (Q.INST [‘s’|->‘s’,‘y’|->‘y’] plusN) >>
 mp_tac (Q.INST [‘s’|->‘s’,‘y’|->‘y’] thenN) >>
 simp [enc_def,syntaxN_def] >> rpt strip_tac >> resolveN >> resolveN >> resolveN
QED
Theorem drivenCounterN:
 x ≠ y ∧ distinctM name ∧ proofK k F (enc [Sym 167;fr;Sym y;syntaxN (Sym x) y])
 (formalsE [x]) (enc [quoteD s]) h path r c P ⇒
 r=enc [Sym 167;quoteD (enc [fr;path]);Sym y;syntaxN (quoteD s) y] ∧
 lowerK k [x] [quoteD s] F r (Lam site (SOME y) (counterN (Var x) y))
 (slotM (markerM name [y]) site y (counterN (Lit s) y)) P
Proof
 strip_tac >> drule_all generatedShapeN >> strip_tac >> gvs [] >> metis_tac [counterN]
QED
Theorem alignedCounterN:
 specWF p ∧ specOnline p st r d ∧ zipG r d=SOME recs ∧
 MEM (enc [Sym i;enc [quoteD s]],Nil,z,c) recs ∧
 issuedK (linkJ f g p r d) p ((enc [Sym i;enc [quoteD s]],Nil,z,c),P) ∧
 ALOOKUP (defsE p) i=SOME (formalsE [x],enc [Sym 167;fr;Sym y;syntaxN (Sym x) y]) ∧
 x ≠ y ∧ distinctM name ∧
 f i (enc [Sym 167;fr;Sym y;syntaxN (Sym x) y])=Lam site (SOME y) (counterN (Var x) y) ∧
 g (labelsJ r) (enc [Sym i;enc [quoteD s]]) z=slotM (markerM name [y]) site y (counterN (Lit s) y) ⇒
 alignedK (linkJ f g p r d) ((enc [Sym i;enc [quoteD s]],Nil,z,c),P)
Proof
 strip_tac >>
 ‘Nil=enc (prune [quoteD s] (MAP Sym [x]))’ by simp [prune_def,staticD_def,quoteD_def,enc_def] >>
 ‘MEM (enc [Sym i;enc [quoteD s]],enc (prune [quoteD s] (MAP Sym [x])),z,c) recs’ by metis_tac [] >>
 ‘LENGTH [x]=LENGTH [quoteD s]’ by simp [] >>
 qpat_x_assum ‘Nil=_’ kall_tac >>
 drule_all reduceL >> disch_then (qspecl_then [‘g’,‘f’,‘P’] mp_tac) >> simp [prune_def,staticD_def,quoteD_def,enc_def] >>
 fs [issuedK_def,formalsE_def,quoteD_def,enc_def] >> gvs [] >>
 Cases_on ‘vs’ >> gvs [enc_def] >>
 metis_tac [SIMP_RULE (srw_ss()) [formalsE_def,quoteD_def,enc_def] drivenCounterN]
QED
val _=export_theory();
