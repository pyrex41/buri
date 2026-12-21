open HolKernel Parse boolLib bossLib DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory WorkProofTheory IssuedTheory ProducingTheory AllocationDataTheory ActiveKeysTheory ActiveSearchTheory AllocationKeysTheory; val _=new_theory "ColumnsK";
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
val [sh,mat,pr,proj,un,bi,sm,ar]=map path ["shapeof","material","primitive","project","unary","binary","small","arithmetic"];
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
open ColumnsJTheory BoundsKTheory Dispatch5Theory ContextHTheory ContractTheory ColumnsETheory Work5Theory HelpersETheory Selection5Theory Pruning6Theory;
Definition shapeK_def:
 shapeK r y b ⇔ ∀v. satC (inferBoundK r b) v ⇒ ∃p. acalls ^sh [y] p ∧ holds p v
End
Theorem literalK:
 shapeK r (quoteD v) (Lit v)
Proof simp [shapeK_def,inferBoundK_def,satC_def] >> qexists_tac ‘quoteD v’ >> simp [holds_literal,quoteD_def] >> direct "shapeof"
QED
Theorem opaqueK:
 t ≠ Sym 8 ∧ t ≠ Sym 38 ∧ t ≠ Sym 7 ⇒ shapeK r (Cell t xs) b
Proof
 simp [shapeK_def] >> rpt strip_tac >> qexists_tac ‘Sym 9’ >> simp [holds_any] >> direct "shapeof"
QED
Theorem variableK:
 shapeK r (Sym i) b
Proof simp [shapeK_def] >> rpt strip_tac >> qexists_tac ‘Sym 9’ >> simp [holds_any] >> direct "shapeof"
QED
Theorem viewK:
 ALOOKUP r i=SOME v ∧ holds pat v ⇒ shapeK r (enc [Sym 38;pat;Sym i]) (Var i)
Proof
 simp [shapeK_def,inferBoundK_def,satC_def] >> rpt strip_tac >> qexists_tac ‘pat’ >> simp [] >> direct "shapeof"
QED
open Dispatch5Theory;
Theorem consK:
 shapeK r x a ∧ shapeK r y z ⇒ shapeK r (enc [Sym 7;x;y]) (Prim ConsK (More a (More z (Lit Nil))))
Proof
 simp [shapeK_def,inferBoundK_def,satC_def] >> rpt strip_tac >> gvs [] >> res_tac >>
 qexists_tac ‘shapeD p' p’ >> simp [holds_pair] >>
 qpat_x_assum ‘acalls _ [y] _’ mp_tac >> qpat_x_assum ‘acalls _ [x] _’ mp_tac >>
 simp [shapeD_def,enc_def] >> MATCH_MP_TAC joinImp >> step "shapeof" 2
QED
Theorem recoverK:
 ∀ys ps bs vs. LIST_REL literalOnlyE ys ps ∧ LIST_REL (shapeK r) ys bs ∧
 LIST_REL fits6 ps vs ∧ satC (inferBoundK r (spine5 (prune ps bs))) (enc (prune ps vs)) ⇒
 ∃qs. LIST_REL (λx p. acalls ^sh [x] p) ys qs ∧ LIST_REL holds qs vs
Proof
 Induct >> Cases_on ‘ps’ >> Cases_on ‘bs’ >> Cases_on ‘vs’ >> simp [] >>
 rpt strip_tac >> Cases_on ‘staticD h’ >> fs [prune_def,spine5_def,enc_def,inferBoundK_def,satC_def]
 >- (fs [literalOnlyE_def,fits6_def] >> gvs [] >> res_tac >>
     qexists_tac ‘quoteD h''::qs’ >> simp [holds_literal] >> simp [quoteD_def] >> direct "shapeof")
 >> fs [shapeK_def] >> res_tac >> metis_tac []
QED
Theorem enterK:
 historyJ f (LENGTH ys) h ∧ acalls ^ent [f;enc ys;h] (edgeD f ps ys why) ∧
 LIST_REL literalOnlyE ys ps ∧ LIST_REL (shapeK r) ys bs ∧
 LIST_REL fits6 ps vs ∧ satC (inferBoundK r (spine5 (prune ps bs))) (enc (prune ps vs)) ⇒
 LIST_REL holds ps vs
Proof
 simp [historyJ_def] >> rpt strip_tac >> drule_all recoverK >> strip_tac >> Cases_on ‘hist’
 >- (gvs [enc_def] >>
 ‘edgeD f ps ys why = enc [Sym 39;canonical f (LENGTH ys);enc ys;Sym 82]’ by metis_tac [w_unique_call,active_frontier] >>
 fs [edgeD_def,canonical_def,blank_columnsE] >> gvs [] >>
 qpat_x_assum ‘LIST_REL fits6 _ _’ mp_tac >> rpt (pop_assum kall_tac) >> qid_spec_tac ‘vs’ >> Induct_on ‘ys’ >> Cases_on ‘vs’ >> simp [holds_any])
 >> ‘LENGTH qs=LENGTH ys’ by metis_tac [LIST_REL_LENGTH] >>
 ‘EVERY (ancestor f (qs:datum list)) (h'::t)’ by (irule compatible_history >> qexists_tac ‘sigs’ >> fs []) >>
 drule_all AllocationKeysTheory.enter_ok >> strip_tac >>
 ‘edgeD f ps ys why=edgeD f rs' ys why'’ by metis_tac [w_unique_call] >>
 fs [edgeD_def] >> gvs []
QED
Theorem projected_viewK:
 (∀v. satC (inferBoundK r e) v ⇒ holds pat v) ⇒ shapeK r (enc [Sym 38;pat;base]) e
Proof
 simp [shapeK_def] >> rpt strip_tac >> qexists_tac ‘pat’ >> simp [] >> direct "shapeof"
QED
val _=export_theory();
