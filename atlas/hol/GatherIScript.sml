open Selection5Theory Link6Theory ActiveKeysTheory ReconstructTheory AgendaTheory IssuedTheory AllocationDataTheory AllocationKeysTheory ProducingTheory FlexRowsTheory DialogTheory HeapTheory HolKernel Parse boolLib bossLib WitnessDataTheory DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory; val _=new_theory "GatherI";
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

open SourceDTheory OriginDTheory;
open InvertTheory;
val iv=[bind_invert,ret_eq,branch_eq,head_eq,tail_eq,equalD_def,truth_def,pairD_def,bind_ret,enc_def];
val [drv,arg,mat,prj,prim,var0]=map path ["drive","args","material","project","primitive","variable"];
val iv=bool1::iv;
fun inv name = simp (eqn name::iv) >> rpt strip_tac >> gvs [];
val zero = simp [Once run_def,ret_def];
val scan=[subD_def,liveD_def,top6_def,enc_def,sourceD_def];
val [ab,ef,cp0,pp,sib,ch,und,br]=map path ["abstraction","effect-proof","call-proof","prim-proof","sibling","chosen","undecided","branch"];


open LexicalTheory alistTheory;
val [sl,ct,wk,psh,fnsh,bd,pr,st,mn]=map path ["select","certify","work","push","finish","bodies","proofs","start","main"];
Definition tableI_def:
 (tableI [] = Nil) ∧
 (tableI ((i,ns,a)::ds) = Cell (rowD (Sym i) ns a) (tableI ds))
End
Definition wfTableI_def:
 wfTableI (ds:(num # datum # datum) list) ⇔ EVERY (λ(i,ns,a). legalI F a) ds
End
Definition belongsI_def:
 belongsI (ds:(num # datum # datum) list) k y ⇔ ∃i ns a. frontI k = Sym i ∧ ALOOKUP ds i = SOME (ns,a) ∧
 checkedD (enc [Sym i]) a y
End
Theorem certifyI:
 ∀n k vs u v. run onlineV3 n ^ct [k;vs;u] unused = ret v ⇒
 ∃c. v = item k vs (frontI u) c
Proof Cases >- zero >> rpt gen_tac >> inv "certify" >> simp [item_def,enc_def,frontI_def]
QED
Theorem selectI:
 ∀ds n k h v. wfTableI ds ∧ run onlineV3 n ^sl [tableI ds;k;h] unused = ret v ⇒
 ∃vs y c. v = item k vs y c ∧ belongsI ds k y
Proof
Induct >- (Cases >- zero >> inv "select" >> fs [tableI_def,headD_def,fail_def,ret_def]) >>
 gen_tac >> PairCases_on ‘h’ >> Cases >- zero >> rpt gen_tac >>
 simp (eqn "select"::tableI_def::rowD_def::iv) >> rpt strip_tac >> gvs [bool1,frontI_def,wfTableI_def]
 >- (drule certifyI >> strip_tac >> drule_all drive_sourceI >>
     simp [belongsI_def,frontI_def,ALOOKUP_def,enc_def] >> metis_tac [])
 >> res_tac >> gvs [belongsI_def,frontI_def,ALOOKUP_def] >> metis_tac []
QED

Inductive doneI:
[~empty:] doneI ds Nil
[~add:] belongsI ds k y ∧ doneI ds rest ⇒ doneI ds (Cell (item k vs y c) rest)
End
Theorem workI:
 ∀n.
 (∀ds todo acc v. wfTableI ds ∧ doneI ds acc ∧
 run onlineV3 n ^wk [tableI ds;todo;acc] unused = ret v ⇒ doneI ds v) ∧
 (∀ds k h rest acc u v. wfTableI ds ∧ doneI ds (Cell u acc) ∧
 run onlineV3 n ^psh [tableI ds;k;h;rest;acc;u] unused = ret v ⇒ doneI ds v)
Proof
 Induct >- simp [run_def,ret_def] >> conj_tac >> rpt gen_tac
 >- (inv "work" >> TRY (drule_all selectI >> strip_tac >> gvs []) >>
     metis_tac [doneI_add])
 >> inv "push" >> metis_tac []
QED




Definition bodiesI_def:
 bodiesI (rs:(datum # datum # datum # datum) list) = enc (MAP (λ(k,vs,y,c). rowD k vs y) rs)
End
Definition proofsI_def:
 proofsI (rs:(datum # datum # datum # datum) list) = enc (MAP (λ(k,vs,y,c). c) rs)
End
Definition linkedI_def:
 linkedI ds r d ⇔ ∃rs. r = bodiesI rs ∧ d = proofsI rs ∧
 EVERY (λ(k,vs,y,c). belongsI ds k y) rs
End
Theorem splitI:
 ∀ds acc. doneI ds acc ⇒ ∀n r d.
 run onlineV3 n ^bd [acc] unused = ret r ∧ run onlineV3 n ^pr [acc] unused = ret d ⇒ linkedI ds r d
Proof
 gen_tac >> ho_match_mp_tac doneI_ind >> rpt conj_tac >> rpt gen_tac >>
 ((Cases_on ‘n’ ORELSE (strip_tac >> Cases_on ‘n’)) >- simp [run_def,ret_def]) >>
 simp (eqn "bodies"::eqn "proofs"::item_def::iv) >> rpt strip_tac >> gvs []
 >- (simp [linkedI_def] >> qexists_tac ‘[]’ >> simp [bodiesI_def,proofsI_def,enc_def])
 >> res_tac >> fs [linkedI_def] >> qexists_tac ‘(k,vs,y,c)::rs'’ >>
 simp [bodiesI_def,proofsI_def,rowD_def,enc_def]
QED

Theorem finishI:
 ∀n ds acc k r d. doneI ds acc ∧ run onlineV3 n ^fnsh [k;acc] unused = ret (enc [k;r;d]) ⇒ linkedI ds r d
Proof Cases >- zero >> rpt gen_tac >> inv "finish" >> metis_tac [splitI]
QED
Theorem startI:
 ∀n ds k r d. wfTableI ds ∧ run onlineV3 n ^st [tableI ds;k] unused = ret (enc [k;r;d]) ⇒ linkedI ds r d
Proof
 Cases >- zero >> rpt gen_tac >> inv "start" >>
 metis_tac [SIMP_RULE (srw_ss()) [enc_def] finishI,CONJUNCT1 (SPEC_ALL workI),doneI_empty]
QED
Theorem mainI:
 ∀n ds s r d. wfTableI ds ∧ run onlineV3 n ^mn [tableI ds;s] unused = ret (enc [rootKey s;r;d]) ⇒ linkedI ds r d
Proof
 Cases >- zero >> rpt gen_tac >> inv "main" >>
 fs [rootKey_def,enc_def] >> metis_tac [SIMP_RULE (srw_ss()) [enc_def] startI]
QED
val _=export_theory();


