open HolKernel Parse boolLib bossLib AllocationDataTheory AllocationKeysTheory ActiveKeysTheory GuardedTheory HeapTheory; val _=new_theory "ProjectK";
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
Definition relayK_def:
 relayK s = enc [Sym 5;Sym 186;enc [Sym 7;enc [Sym 19;Sym 113];enc [Sym 43;Sym 36]];enc [Sym 19;enc [Sym 8;Cell s Nil]]]
End
Definition inputK_def:
 inputK s = enc [enc [Sym 2;enc [Sym 113;Sym 36];enc [Sym 5;Sym 190;enc [Sym 7;enc [Sym 7;Sym 113;Sym 36];Sym 36];Sym 36]];
 enc [Sym 190;enc [Sym 113;Sym 36];relayK s];
 enc [Sym 186;enc [Sym 57;Sym 58];enc [Sym 19;enc [Sym 19;Sym 57]]]]
End
Definition rkK_def:
 rkK s = enc [Sym 190;enc [shapeD (packetKey s) (Sym 9);Sym 9]]
End
Definition pkK_def:
 pkK s = enc [Sym 186;enc [shapeD (packetKey s) (Sym 9);quoteD s]]
End
Definition outK_def:
 outK s = enc [enc [pkK s;enc [Sym 57];quoteD s];
  enc [rkK s;enc [Sym 113;Sym 36];enc [Sym 39;pkK s;enc [enc [Sym 7;enc [Sym 38;packetKey s;enc [Sym 19;Sym 113]];enc [Sym 43;Sym 36]]];Sym 32]];
  enc [rootKey s;enc [Sym 36];enc [Sym 39;rkK s;enc [enc [Sym 7;enc [Sym 7;quoteD s;Sym 36];Sym 36];Sym 36];Sym 32]]]
End
Definition traceK_def:
 traceK = enc [enc [Sym 19;enc [Sym 19;Sym 116]];enc [Sym 121;enc [Sym 7;enc [Sym 19;Sym 116];enc [Sym 176;Sym 116]];enc [Sym 19;Sym 166]];
 enc [Sym 121;enc [Sym 7;enc [Sym 7;Sym 116;Sym 116];Sym 116];Sym 116]]
End
Theorem onlineK:
 specOnline (inputK s) s (outK s) traceK
Proof
 simp [specOnline_def,acalls_def,inputK_def,relayK_def,outK_def,traceK_def,rkK_def,pkK_def,rootKey_def,packetKey_def,quoteD_def,shapeD_def,enc_def] >>
 MATCH_MP_TAC clockF >> BETA_TAC >> gen_tac >> CONV_TAC (LAND_CONV (driveconv NO_CONV)) >> REFL_TAC
QED
val _=export_theory();
