open HolKernel Parse boolLib bossLib AllocationDataTheory AllocationKeysTheory ActiveKeysTheory GuardedTheory HeapTheory; val _=new_theory "GraphBoundary";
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
val mn=path "main";
val equations=map #5 rules;
val fuel=funpow 26 numSyntax.mk_suc “n:num”;
Definition sameSrc_def:
 sameSrc = enc [enc [Sym 2;enc [Sym 113;Sym 36];enc [Sym 17;Sym 113;Sym 113]]]
End
Definition sameKey_def:
 sameKey s = enc [Sym 2;enc [quoteD s;Sym 9]]
End
Definition sameOut_def:
 sameOut s = enc [sameKey s;enc [enc [sameKey s;enc [Sym 36];quoteD (Sym 1)]];
                  enc [enc [Sym 17;Sym 116;Sym 116]]]
End
val branch_rules = [prove(“branch (Sym 1) a b = a”,simp [branch_def]),
                    prove(“branch (Sym 0) a b = b”,simp [branch_def])];
val reduce5 = FIRST_CONV (map REWR_CONV (branch_rules @
  [bind_ret,HD,TL] @ List.concat(map CONJUNCTS [headD_def,tailD_def,pairD_def,numberD_def]) @ equations));
fun driveconv t =
 let val (h,args)=strip_comb t
     val lab=if is_const h then fst(dest_const h) else ""
 in if lab="ret" then ALL_CONV t
    else if lab="bind" then (LAND_CONV driveconv THENC REWR_CONV bind_ret THENC BETA_CONV THENC driveconv) t
    else if lab="equalD" then SIMP_CONV (srw_ss()) [equalD_def,truth_def] t
    else ((BETA_CONV ORELSEC reduce5) THENC driveconv) t
 end;
Theorem actual_fold:
 run onlineV3 ^fuel ^mn [sameSrc;s] unused = ret (sameOut s)
Proof
 PURE_REWRITE_TAC [sameSrc_def,sameOut_def,sameKey_def,quoteD_def,enc_def] >> CONV_TAC (LAND_CONV driveconv) >> REFL_TAC
QED
Theorem impossible4:
 ¬cert4 p q N l (Prim opn args) r (Lit v)
Proof
 PURE_ONCE_REWRITE_TAC [cert4_cases] >> simp [leaf_def]
QED
Theorem counterexample:
 run onlineV3 ^fuel ^mn [sameSrc;s] unused = ret (sameOut s) ∧
 ¬cert4 p q N [(113,s);(36,x)]
   (Prim EqK (More (Var 113) (More (Var 113) (Lit Nil)))) [(36,x)] (Lit (Sym 1))
Proof simp [actual_fold,impossible4]
QED



Definition tailSrc_def:
 tailSrc = enc [enc [Sym 2;enc [Sym 113;Sym 36];enc [Sym 5;Sym 300;Sym 36;Sym 113]];
                enc [Sym 300;enc [Sym 57;Sym 301];enc [Sym 7;Sym 57;Sym 301]]]
End
Definition tailKey_def:
 tailKey s = enc [Sym 300;enc [Sym 9;quoteD s]]
End
Definition tailOut_def:
 tailOut s = enc [sameKey s;
   enc [enc [tailKey s;enc [Sym 57];enc [Sym 7;Sym 57;quoteD s]];
        enc [sameKey s;enc [Sym 36];enc [Sym 39;tailKey s;enc [Sym 36];Sym 32]]];
   enc [enc [Sym 7;Sym 116;Sym 116];enc [Sym 121;Sym 116;Sym 116]]]
End
val deep=funpow 46 numSyntax.mk_suc “n:num”;
Theorem actual_tail:
 run onlineV3 ^deep ^mn [tailSrc;s] unused = ret (tailOut s)
Proof
 PURE_REWRITE_TAC [tailSrc_def,tailOut_def,sameKey_def,tailKey_def,quoteD_def,enc_def] >>
 CONV_TAC (LAND_CONV driveconv) >> REFL_TAC
QED
val _=export_theory();
