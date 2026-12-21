open Selection5Theory Link6Theory ActiveKeysTheory ReconstructTheory AgendaTheory IssuedTheory AllocationDataTheory AllocationKeysTheory ProducingTheory FlexRowsTheory DialogTheory HeapTheory HolKernel Parse boolLib bossLib WitnessDataTheory DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory; val _=new_theory "Lexical";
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

Inductive legalI:
[~lookup:] legalI F (Sym i)
[~quote:] legalI F (enc [Sym 8;v])
[~closure:] legalI F a ⇒ legalI F (enc [Sym 167;p;Sym i;a])
[~effect:] legalI F a ⇒ legalI F (enc [Sym 43;a])
[~test:] legalI F a ∧ legalI F b ∧ legalI F c ⇒ legalI F (enc [Sym 15;a;b;c])
[~call:] legalI T xs ⇒ legalI F (Cell (Sym 5) (Cell f xs))
[~operator:] ¬MEM i [8;167;43;15;5;38;39] ∧ legalI T xs ⇒ legalI F (Cell (Sym i) xs)
[~empty:] legalI T Nil
[~more:] legalI F a ∧ legalI T xs ⇒ legalI T (Cell a xs)
End
Theorem drivingI:
 ∀args x. legalI args x ⇒
 ∀n ns ps h z v. run onlineV3 n (if args then ^arg else ^drv) [x;ns;ps;h;z] unused = ret v ⇒
 subD (if args then ArgsD else NodeD) (frontI v) (sourceD (if args then ChildrenD else BodyD) z x)
Proof
ho_match_mp_tac legalI_ind >> simp [subD_def] >> rpt conj_tac >> rpt gen_tac >>
 ((Cases_on ‘n’ ORELSE (strip_tac >> rpt gen_tac >> Cases_on ‘n’)) >- zero) >>
 simp (eqn "drive"::eqn "args"::iv) >> rpt strip_tac >> gvs [bool1,frontI_def,sourceD_def] >>
 TRY (drule variableI >> simp [liveD_def] >> metis_tac [MEM] >> NO_TAC) >>
 TRY (fs [liveD_def] >> NO_TAC) >>
 FIRST [drule abstractionI,drule effectI,drule branchI,drule callI,drule siblingI,
   (drule_at Any primI >> simp [])] >>
 simp [subD_def] >> strip_tac >> gvs [] >> metis_tac []
QED
Theorem drive_sourceI:
 legalI F a ∧ run onlineV3 n ^drv [a;ns;ps;h;z] unused = ret v ⇒
 checkedD z a (frontI v)
Proof
 strip_tac >> drule drivingI >> simp [subD_def,checkedD_def,EVERY_MEM] >> metis_tac []
QED
val _=export_theory();
