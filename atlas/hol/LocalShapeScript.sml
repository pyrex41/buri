open Selection5Theory Link6Theory ActiveKeysTheory ReconstructTheory AgendaTheory IssuedTheory AllocationDataTheory AllocationKeysTheory ProducingTheory FlexRowsTheory DialogTheory HeapTheory HolKernel Parse boolLib bossLib WitnessDataTheory DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory; val _=new_theory "LocalShape";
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
Datatype:
 syntaxS = DoneS datum | SendS syntaxS | BindS num num syntaxS | JumpS num
End
Definition coreS_def:
 (coreS (DoneS v) = quoteD v) ∧
 (coreS (SendS u) = enc [Sym 43;coreS u]) ∧
 (coreS (BindS p v u) = enc [Sym 167;Sym p;Sym v;coreS u]) ∧
 (coreS (JumpS i) = enc [Sym 5;Sym i])
End
Definition pathsS_def:
 (pathsS z (DoneS v) = []) ∧
 (pathsS z (SendS u) = pathsS (Cell (Num 0) z) u) ∧
 (pathsS z (BindS p v u) = z::pathsS (Cell (Num 0) z) u) ∧
 (pathsS z (JumpS i) = [])
End
Definition jumpsS_def:
 (jumpsS (DoneS v) = []) ∧
 (jumpsS (SendS u) = jumpsS u) ∧
 (jumpsS (BindS p v u) = jumpsS u) ∧
 (jumpsS (JumpS i) = [i])
End
Definition keyS_def:
 keyS (i:num) = enc [Sym i;Nil]
End
Theorem run_done:
 acalls ^dr [coreS (DoneS v);ns;ps;h;z] (Cell (quoteD v) (Sym 166))
Proof simp [coreS_def,quoteD_def] >> direct "drive"
QED
Theorem run_send:
 acalls ^dr [coreS u;ns;ps;h;Cell (Num 0) z] (Cell bodyS c) ⇒
 acalls ^dr [coreS (SendS u);ns;ps;h;z]
  (Cell (enc [Sym 43;bodyS]) (enc [Sym 176;c]))
Proof
 ‘acalls ^ef [Cell bodyS c] (Cell (enc [Sym 43;bodyS]) (enc [Sym 176;c]))’ by
 (simp [enc_def] >> direct "effect-proof") >>
 pop_assum mp_tac >> simp [coreS_def,enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem run_bind:
 acalls ^dr [coreS u;Cell (Sym v) ns;Cell (Sym 9) ps;h;Cell (Num 0) z] (Cell bodyS c) ⇒
 acalls ^dr [coreS (BindS p v u);ns;ps;h;z]
  (Cell (enc [Sym 167;quoteD (enc [Sym p;z]);Sym v;bodyS]) (enc [Sym 175;z;Sym p;c]))
Proof
 ‘acalls ^ab [Sym p;Sym v;z;Cell bodyS c]
   (Cell (enc [Sym 167;quoteD (enc [Sym p;z]);Sym v;bodyS]) (enc [Sym 175;z;Sym p;c]))’ by
   (simp [quoteD_def,enc_def] >> direct "abstraction") >>
 pop_assum mp_tac >>
 simp [coreS_def,enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem run_jump:
 EVERY (ActiveKeys$ancestor (Sym i) ([]:datum list)) h ⇒
 ∃why. acalls ^dr [coreS (JumpS i);ns;ps;enc h;z]
   (Cell (enc [Sym 39;keyS i;Nil;why]) (enc [Sym 121]))
Proof
 strip_tac >>
 mp_tac (Q.INST [‘f’|->‘Sym i’,‘ps’|->‘[]’,‘ys’|->‘[]’,‘xs’|->‘[]’] choose5) >>
 simp [] >> disch_then (qx_choose_then ‘why’ (assume_tac o CONJUNCT1)) >> gvs [ActiveSearchTheory.edgeD_def,ActiveSearchTheory.prune_def,prune_def,keyS_def,enc_def] >>
 qexists_tac ‘why’ >>
 ‘acalls ^ar [Nil;ns;ps;enc h;z] (Cell Nil Nil)’ by direct "args" >>
 ‘acalls ^cp0 [Sym i;Cell Nil Nil;enc h]
   (Cell (Cell (Sym 39) (Cell (Cell (Sym i) (Cell Nil Nil)) (Cell Nil (Cell why Nil)))) (Cell (Sym 121) Nil))’ by
 (qpat_x_assum ‘acalls ^ent _ _’ mp_tac >> step "call-proof" 1) >>
 pop_assum mp_tac >> pop_assum mp_tac >> simp [coreS_def,enc_def] >>
 MATCH_MP_TAC joinImp >> step "drive" 2
QED




Theorem select_firstS:
 acalls ^pa [ns;ps] dyn ∧ acalls ^dr [a;ns;ps;h;enc [f]] (Cell bodyS c) ⇒
 acalls ^sl [Cell (rowD f ns a) defs;enc [f;ps];h] (item (enc [f;ps]) dyn bodyS c)
Proof
 strip_tac >>
 ‘acalls ^ct [enc [f;ps];dyn;Cell bodyS c] (item (enc [f;ps]) dyn bodyS c)’ by
    (simp [item_def] >> direct "certify") >>
 pop_assum mp_tac >> pop_assum mp_tac >> pop_assum mp_tac >>
 simp [rowD_def,enc_def] >> MATCH_MP_TAC joinImp >>
 MATCH_MP_TAC joinImp >> step "select" 3
QED
Theorem select_nextS:
 j ≠ i ∧ acalls ^sl [defs;enc [Sym i;ps];h] result ⇒
 acalls ^sl [Cell (rowD (Sym j) ns a) defs;enc [Sym i;ps];h] result
Proof
 simp [rowD_def,enc_def] >> disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >> step "select" 1
QED
val _=export_theory();
