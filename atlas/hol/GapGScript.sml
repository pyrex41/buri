open HolKernel Parse boolLib bossLib AllocationDataTheory AllocationKeysTheory ActiveKeysTheory GuardedTheory HeapTheory; val _=new_theory "GapG";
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
Definition foldedG_def:
 foldedG s = Prim HdK (More (Lit (Cell s Nil)) (Lit Nil))
End
Theorem no_literalG:
 ∀pf. codeC pf = Lit x ⇒ resultC pf ≠ PairV a b
Proof Induct >> simp [codeC_def,resultC_def] >> rw []
QED
Theorem no_projectionG:
 ∀pf. validC ctx pf ⇒ codeC pf ≠ foldedG s
Proof
 Induct >> simp [codeC_def,validC_def,foldedG_def] >> rw [] >> gvs [] >>
 fs [foldedG_def] >> metis_tac [no_literalG]
QED
Theorem no_tailG:
 ∀pf. validC ctx pf ⇒ codeC pf ≠ More (foldedG s) rest
Proof
 Induct >> simp [codeC_def,validC_def] >> rw [] >> gvs [] >> metis_tac [no_projectionG]
QED
Theorem no_vectorG:
 ∀pf. validC ctx pf ⇒ codeC pf ≠ More a (More (foldedG s) rest)
Proof
 Induct >> simp [codeC_def,validC_def] >> rw [] >> gvs [] >> metis_tac [no_tailG]
QED
Theorem no_checkG:
 ¬checkC ctx (More a (More (foldedG s) rest)) pat pf
Proof metis_tac [checkC_def,no_vectorG]
QED
Theorem impossibleG:
 ¬certF p q N [(57,Nil);(58,t)] pickBody r (Lit s)
Proof
 ‘∀v. ¬pure5 [(57,Nil);(58,t)] pickBody v’ by
 (gen_tac >> strip_tac >> drule (Q.INST [‘p’ |-> ‘[]’] pure_run) >>
  simp [ready5_def] >> strip_tac >>
  qexistsl_tac [‘SUC (SUC (SUC m))’,‘initial’] >>
  simp [pickBody_def,evalK_def,nextK_def,argsK_def,stepK_def,liftK_def,headD_def,fail_def] >> rw []) >>
 simp [pickBody_def] >> PURE_ONCE_REWRITE_TAC [certF_cases] >> fs [pickBody_def,leaf_def]
QED
Theorem gapG:
 ALOOKUP p i = SOME ([57;58],pickBody) ∧ ALOOKUP q j = SOME ([57],Lit s) ∧
 closedF p q N ⇒
 ¬certF p q N l (Named i (More (packet a) (More (foldedG s) (Lit Nil)))) r
                (Named j (More (packet b) (Lit Nil)))
Proof
 ‘∀v. ¬pure5 l (More (packet a) (More (foldedG s) (Lit Nil))) v’ by
 (gen_tac >> PURE_ONCE_REWRITE_TAC [pure5_cases] >> simp [leaf_def,impure_packet]) >>
 strip_tac >> PURE_ONCE_REWRITE_TAC [certF_cases] >>
 simp [no_checkG,leaf_def,named_impure,prove(“leaf l (packet a) = NONE”,simp [packet_def,leaf_def])] >>
 rpt strip_tac >> gvs [closedF_def] >>
 Cases_on ‘plan6 l ps (More (packet a) (More (foldedG s) (Lit Nil))) (More (packet b) (Lit Nil)) obs’ >> simp [] >>
 drule must_allow_nilF >> strip_tac >> disj2_tac >> qexists_tac ‘[Nil;t]’ >> simp [] >> metis_tac [impossibleG]
QED
Definition sourceG_def:
 sourceG s = enc [enc [Sym 2;enc [Sym 113;Sym 36];
    enc [Sym 5;Sym 186;enc [Sym 7;Sym 113;enc [Sym 43;Sym 36]];enc [Sym 19;enc [Sym 8;Cell s Nil]]]];
      enc [Sym 186;enc [Sym 57;Sym 58];enc [Sym 19;Sym 57]]]
End
Definition traceG_def:
 traceG = enc [enc [Sym 19;Sym 116];enc [Sym 121;enc [Sym 7;Sym 116;enc [Sym 176;Sym 116]];enc [Sym 19;Sym 166]]]
End
Theorem folded_onlineG:
 specOnline (sourceG s) s (residualF s) traceG
Proof
 simp [specOnline_def,acalls_def,sourceG_def,residualF_def,traceG_def,namesF_def,rootKey_def,packetKey_def,quoteD_def,shapeD_def,enc_def] >>
 MATCH_MP_TAC clockF >> BETA_TAC >> gen_tac >> CONV_TAC (LAND_CONV (driveconv NO_CONV)) >> REFL_TAC
QED
Theorem folded_wfG:
 specWF (sourceG s)
Proof
 simp [specWF_def] >>
 qexists_tac ‘[(2,enc [Sym 113;Sym 36],enc [Sym 5;Sym 186;enc [Sym 7;Sym 113;enc [Sym 43;Sym 36]];enc [Sym 19;enc [Sym 8;Cell s Nil]]]);(186,enc [Sym 57;Sym 58],enc [Sym 19;Sym 57])]’ >>
 simp [tableI_def,wfTableI_def,ALOOKUP_def] >> rpt conj_tac
 >- simp [sourceG_def,enc_def,rowD_def]
 >- (simp [enc_def] >> irule legalI_call >> irule legalI_more >> reverse conj_tac
     >- (irule legalI_more >> simp [legalI_empty] >> irule legalI_operator >>
         simp [legalI_more,legalI_empty,SIMP_RULE (srw_ss()) [enc_def] legalI_quote]) >>
     irule legalI_operator >> simp [legalI_more,legalI_lookup,legalI_empty,SIMP_RULE (srw_ss()) [enc_def] legalI_effect])
 >- (simp [enc_def] >> irule legalI_operator >> simp [legalI_more,legalI_lookup,legalI_empty])
 >> rpt strip_tac >> gvs []
 >- (qexists_tac ‘[113;36]’ >> simp [] >>
     PURE_REWRITE_TAC [prove(“enc [Sym 5;f;x;y] = Cell (Sym 5) (Cell f (enc [x;y]))”,simp [enc_def])] >>
     irule scopedI_call >> reverse conj_tac >- (qexistsl_tac [‘enc [Sym 19;Sym 57]’,‘[57;58]’] >> simp [ALOOKUP_def]) >>
     simp [scopedI_variable] >> rpt strip_tac >> gvs [scopedI_variable] >> TRY (irule scopedI_unary >> simp [scopedI_literal] >> NO_TAC) >> irule scopedI_binary >> simp [scopedI_variable] >> irule scopedI_unary >> simp [scopedI_variable])
 >> qexists_tac ‘[57;58]’ >> simp [] >> irule scopedI_unary >> simp [scopedI_variable]
QED
Definition callG_def:
 callG s = Named 186 (More (packet (Var 113)) (More (foldedG s) (Lit Nil)))
End
Definition srcG_def:
 srcG s : functions = [(2,[113;36],(callG s));(186,[57;58],pickBody)]
End
Theorem folded_tablesG:
 tableS NONE (srcG s) (sourceG s) ∧ tableS (SOME (namesF s)) (slimS s) (residualF s)
Proof
 simp [sourceG_def,residualF_def,srcG_def,callG_def,foldedG_def,slimS_def,afterS_def,eff6_def,packet_def,pickBody_def] >>
 conj_tac >> NTAC 3 (simp [Once tableS_cases,enc_def,namesF_def,packetKey_def,quoteD_def,shapeD_def]) >>
 REPEAT (CHANGED_TAC (simp [Once wireS_cases,enc_def,namesF_def,quoteD_def,packetKey_def,shapeD_def]))
QED
Theorem folded_refutationG:
 specWF (sourceG s) ∧ specOnline (sourceG s) s (residualF s) traceG ∧
 tableS NONE (srcG s) (sourceG s) ∧ tableS (SOME (namesF s)) (slimS s) (residualF s) ∧
 (∀i j. namesF s i = namesF s j ⇔ i=j) ∧
 ¬∃N. closedF (srcG s) (slimS s) N ∧ certF (srcG s) (slimS s) N [(113,s);(36,x)] (callG s) [(36,x)] (afterS s)
Proof
 simp [folded_wfG,folded_onlineG,folded_tablesG] >> conj_tac
 >- (simp [namesF_def] >> metis_tac []) >>
 simp [callG_def,afterS_def] >> metis_tac [gapG,
   prove(“ALOOKUP (srcG s) 186 = SOME ([57;58],pickBody)”,simp [srcG_def,ALOOKUP_def]),
   prove(“ALOOKUP (slimS s) 186 = SOME ([57],Lit s)”,simp [slimS_def,ALOOKUP_def])]
QED
val _=export_theory();



