open rich_listTheory HolKernel Parse boolLib bossLib AllocationDataTheory AllocationKeysTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory; val _=new_theory "Selection5";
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
val hl=path "holes" and ent=path "enter" and sh=path "shapeof";
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Theorem v5_holes_run:
 ∀xs. acalls ^hl [enc xs] (blanks (LENGTH xs))
Proof
 Induct >- (simp [blanks_def,enc_def] >> direct "holes") >>
 gen_tac >> pop_assum mp_tac >> simp [blanks_def,enc_def] >> step "holes" 1
QED
Theorem v5_actuals_run:
 ∀xs. acalls ^act [enc xs;blanks (LENGTH xs)] (enc xs)
Proof
 ‘acalls ^kn [Sym 9] (Sym 0)’ by
 (simp [acalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> simp (pairD_def :: eqn "known" :: sim)) >>
 Induct >- (simp [blanks_def,enc_def] >> direct "actuals") >>
 gen_tac >> pop_assum mp_tac >> pop_assum mp_tac >>
 simp [blanks_def,enc_def,GSYM AND_IMP_INTRO] >> MATCH_MP_TAC joinImp >> step "actuals" 2
QED
Theorem v5_frontier:
 acalls ^ent [f;enc xs;Nil] (enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82])
Proof
 ‘acalls ^fo [f;enc xs;blanks (LENGTH xs);Sym 82]
    (enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82])’ by
 (mp_tac (SPEC “xs:datum list” v5_actuals_run) >> simp [enc_def,canonical_def] >> step "fold" 1) >>
 pop_assum mp_tac >> mp_tac (SPEC “xs:datum list” v5_holes_run) >>
 simp [GSYM AND_IMP_INTRO] >> MATCH_MP_TAC joinImp >> step "enter" 2
QED
Theorem prune_holes5:
 ∀xs. prune (REPLICATE (LENGTH xs) (Sym 9)) xs = xs
Proof Induct >> simp [REPLICATE,prune_def]
QED
Theorem choose5:
 EVERY (ancestor f ps) h ∧ LIST_REL holds ps ys ∧
 LIST_REL (λx p. acalls ^sh [x] p) xs ps ⇒
 ∃rs why. acalls ^ent [f;enc xs;enc h] (edgeD f rs xs why) ∧
 LIST_REL holds rs ys ∧ restore rs (prune rs ys) = SOME ys ∧
 MEM why [Sym 32;Sym 72;Sym 82]
Proof
 Cases_on ‘h’
 >- (strip_tac >> qexistsl_tac [‘REPLICATE (LENGTH xs) (Sym 9)’,‘Sym 82’] >>
     ‘LENGTH ys = LENGTH xs’ by metis_tac [LIST_REL_LENGTH] >>
     ‘LIST_REL holds (REPLICATE (LENGTH xs) (Sym 9)) ys’ by metis_tac [generic_rebuild,restore_exact] >>
     simp [restore_exact,edgeD_def,prune_holes5,enc_def] >>
     metis_tac [REWRITE_RULE [canonical_def,enc_def,CONJUNCT1 (SPEC_ALL blanks_rebuild)] v5_frontier]) >>
 strip_tac >> drule_all AllocationKeysTheory.enter_ok >> strip_tac >>
 qexistsl_tac [‘rs'’,‘why’] >> simp [restore_exact]
QED
val _=export_theory();


