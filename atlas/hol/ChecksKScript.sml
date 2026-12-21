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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; val _=new_theory "ChecksK";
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
open ShapeWireTheory ContractCaptureTheory;
open alistTheory AgendaFTheory ContractDriverTheory ContractGraphTheory ShapeGapTheory Gap5Theory Inter6Theory
 Checked6Theory Pure5Theory Pruning6Theory SiteITheory GatherITheory InvertTheory LexicalTheory;
open ContractTheory RepairFTheory MixedFTheory;
open GapGTheory RetainedGTheory SynthGTheory RowsGTheory;
Theorem defsK:
 defsE (inputK s)=[(2,enc [Sym 113;Sym 36],enc [Sym 5;Sym 190;enc [Sym 7;enc [Sym 7;Sym 113;Sym 36];Sym 36];Sym 36]);
 (190,enc [Sym 113;Sym 36],relayK s);(186,enc [Sym 57;Sym 58],enc [Sym 19;enc [Sym 19;Sym 57]])]
Proof
 irule (prove(“tableI ds=p ⇒ defsE p=ds”,simp [GSYM AND_IMP_INTRO] >> metis_tac [decodeE])) >>
 simp [inputK_def,tableI_def,rowD_def,enc_def]
QED
fun expand th = strip_assume_tac (SIMP_RULE (srw_ss()) [enc_def] (ONCE_REWRITE_RULE [proofK_cases] th));
val unwind = REPEAT (qpat_x_assum ‘proofK _ _ _ _ _ _ _ _ _ _’ expand >> gvs []);
val prep = simp [issuedK_def,defsK,ALOOKUP_def,pkK_def,rkK_def,rootKey_def,relayK_def,formalsE_def,localK_def] >>
 rpt strip_tac >> gvs [directK_def,leftK_def,rightK_def,ALOOKUP_def,prune_def,staticD_def,shapeD_def,quoteD_def,packetKey_def,enc_def] ;
Theorem pickerK:
 issuedK (directK s) (inputK s) ((pkK s,v,quoteD s,c),P) ⇒
 alignedK (directK s) ((pkK s,v,quoteD s,c),P)
Proof
 simp [alignedK_def] >> prep >> unwind >>
 irule (REWRITE_RULE [quoteD_def] lowerK_fold) >>
 simp [scopeJ_def,visibleJ_def,used_def,headH_def,pickBody_def] >>
 rpt strip_tac >> gvs [REWRITE_RULE [shapeD_def,packetKey_def,quoteD_def,enc_def] nestedJ,probeE_def,computeE_def,argsK_def,stepK_def,ALOOKUP_def,liftK_def,headD_def,ret_def]
QED
Definition rootY_def:
 rootY s=enc [Sym 39;rkK s;enc [enc [Sym 7;enc [Sym 7;quoteD s;Sym 36];Sym 36];Sym 36];Sym 32]
End
Definition relayY_def:
 relayY s=enc [Sym 39;pkK s;enc [enc [Sym 7;enc [Sym 38;packetKey s;enc [Sym 19;Sym 113]];enc [Sym 43;Sym 36]]];Sym 32]
End
fun replayCall th =
 let val call=concl th
     val f=rand(rator(rhs(concl(REWRITE_CONV [acalls_def] call))))
     val out=rand(rhs(concl(driveconv NO_CONV (mk_comb(f,fuel)))))
     val fact=prove(mk_comb(rator call,out),simp [acalls_def] >> MATCH_MP_TAC clockF >> BETA_TAC >> gen_tac >> CONV_TAC (LAND_CONV (driveconv NO_CONV)) >> REFL_TAC)
 in assume_tac (MATCH_MP (GEN_ALL Work5Theory.w_unique_call) (CONJ th fact)) end;
val variables = REPEAT(qpat_x_assum ‘acalls [F;T;F;T;F;T] _ _’ replayCall >> gvs []);
val ops = REPEAT(qpat_x_assum ‘acalls [F;T;T;T;F;T] _ _’ replayCall >> gvs []);
Theorem historiesK:
 specLegalRow (inputK s) key h e ⇒
 historyJ (Sym 190) 2 (enc h) ∧ historyJ (Sym 186) 2 (enc h)
Proof
 PairCases_on ‘key’ >> simp [specLegalRow_def,historyJ_def] >> rpt strip_tac >>
 qexists_tac ‘signaturesE (defsE (inputK s))’ >> simp [] >>
 rpt conj_tac >> TRY (irule arityE >> simp [defsK] >> NO_TAC) >>
 simp [defsK,signaturesE_def,argsK_def,enc_def]
QED
val startRow = prep >> unwind >> variables >> ops >> drule historiesK >> strip_tac >>
 mp_tac (Q.INST [‘s’|->‘s’] keysK) >> strip_tac >>
 gvs [REWRITE_RULE [quoteD_def] ClosureGTheory.exactG,REWRITE_RULE [shapeD_def,packetKey_def,quoteD_def,enc_def] nestedJ] >>
 simp [firstK_def,firstH_def,callK_def,sendK_def,routeK_def,opH_def,leaf_def,ALOOKUP_def,quoteD_def];
val finishRow = simp [rootY_def,relayY_def,edgeD_def,rkK_def,pkK_def,prune_def,staticD_def,shapeD_def,packetKey_def,quoteD_def,enc_def,spine5_def,opH_def,leaf_def,ALOOKUP_def,packet_def,eff6_def,projectK_def] >>
 REPEAT (FIRST [conj_tac,irule (REWRITE_RULE [enc_def] consK),irule variableK,irule (REWRITE_RULE [quoteD_def] literalK),irule opaqueK >> simp [] >> NO_TAC]);
Theorem mainRowK:
 issuedK (directK s) (inputK s) ((rootKey s,v,rootY s,c),P) ⇒
 localK (directK s) ((rootKey s,v,rootY s,c),P)
Proof
 startRow >>
 qexistsl_tac [‘[shapeD (packetKey s) (Sym 9);Sym 9]’,‘[enc [Sym 7;enc [Sym 7;quoteD s;Sym 36];Sym 36];Sym 36]’,‘Sym 32’,
 ‘[Prim ConsK (More (Prim ConsK (More (Lit s) (More (Var 36) (Lit Nil)))) (More (Var 36) (Lit Nil)));Var 36]’] >>
 finishRow
QED
Theorem relayRowK:
 issuedK (directK s) (inputK s) ((rkK s,v,relayY s,c),P) ⇒
 localK (directK s) ((rkK s,v,relayY s,c),P)
Proof
 startRow >>
 qexistsl_tac [‘[shapeD (packetKey s) (Sym 9);quoteD s]’,‘[enc [Sym 7;enc [Sym 38;packetKey s;enc [Sym 19;Sym 113]];enc [Sym 43;Sym 36]];quoteD s]’,‘Sym 32’,
 ‘[packet (projectK 113);Lit s]’] >>
 finishRow >> TRY (simp [folded_pureG] >> NO_TAC) >>
 irule (REWRITE_RULE [enc_def] projected_viewK) >>
 simp [inferBoundK_def,componentK_def,ALOOKUP_def,satC_def,REWRITE_RULE [packetKey_def,shapeD_def,quoteD_def,enc_def] ClosureGTheory.pairG]
QED
Theorem allRowsK:
 zipG (outK s) traceK=SOME (MAP FST checks) ∧ EVERY (issuedK (directK s) (inputK s)) checks ⇒
 EVERY (localK (directK s)) checks
Proof
 simp [outK_def,traceK_def,zipG_def,enc_def,EVERY_MEM] >> rpt strip_tac >>
 PairCases_on ‘e’ >> res_tac >>
 ‘MEM (FST ((e0,e1,e2,e3),e4)) (MAP FST checks)’ by metis_tac [MEM_MAP] >>
 qpat_x_assum ‘_ = MAP FST checks’ (assume_tac o SYM) >>
 gvs [GSYM (REWRITE_RULE [enc_def] rootY_def),GSYM (REWRITE_RULE [enc_def] relayY_def)] >>
 FIRST [irule mainRowK,irule relayRowK,
        irule (SIMP_RULE (srw_ss()) [] (Q.INST [‘checks’|->‘[row]’] dischargeK)) >> irule pickerK] >> res_tac >> simp []
QED
Theorem issuedClosureK:
 ∀s. specWF (inputK s) ∧ specOnline (inputK s) s (outK s) traceK ∧
 specUniqueTargets (outK s) traceK ∧ specSitesResolved (inputK s) (outK s) traceK ∧
 specEntry (inputK s) s (outK s) traceK ∧
 ∃checks. zipG (outK s) traceK=SOME (MAP FST checks) ∧
 EVERY (issuedK (directK s) (inputK s)) checks ∧ EVERY (localK (directK s)) checks ∧
 closedBound (leftK s) (rightK s) (netH (directK s))
Proof
 gen_tac >> mp_tac (Q.SPECL [‘directK s’,‘inputK s’,‘s’] driverK) >>
 simp [directK_def,wfK,onlineK] >> strip_tac >> qexists_tac ‘checks’ >>
 metis_tac [REWRITE_RULE [directK_def] allRowsK]
QED
val _=export_theory();
