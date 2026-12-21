open Selection5Theory Link6Theory ActiveKeysTheory ReconstructTheory AgendaTheory IssuedTheory AllocationDataTheory AllocationKeysTheory ProducingTheory FlexRowsTheory DialogTheory HeapTheory HolKernel Parse boolLib bossLib WitnessDataTheory DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory; val _=new_theory "ColumnsE";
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
open InvertTheory HelpersETheory OrderedTheory ContractGraphTheory Work5Theory;
val iv=[bind_invert,ret_eq,branch_eq,head_eq,tail_eq,equalD_def,truth_def,pairD_def,bind_ret,enc_def];
val iv=bool1::iv;
fun inv name = simp (eqn name::iv) >> rpt strip_tac >> gvs [];
val zero = simp [Once run_def,ret_def];

val sh=path "shapeof";
open ActiveSearchTheory;
Theorem shape_staticE:
 HelpersE$tidy ok x ∧ acalls ^sh [x] p ∧ staticD p ⇒ x = p
Proof
 simp [tidy_def,acalls_def,yields_def,staticD_def,plain_def,vw_def,shapeD_def,quoteD_def,enc_def] >>
 rpt strip_tac >> gvs [] >>
 qpat_x_assum ‘∀n. _ ⇒ run _ _ _ _ _ = ret (Cell (Sym 8) _)’ (fn th =>
    mp_tac (SPEC (numSyntax.mk_suc (rand (rator (fst (dest_imp (snd (dest_forall (concl th)))))))) th)) >>
 simp (eqn "shapeof"::iv) >> rpt strip_tac >> gvs [bool1]
QED

Definition literalOnlyE_def:
 literalOnlyE x p ⇔ staticD p ⇒ x = p
End
Definition safeEdgeE_def:
 safeEdgeE f raw y ⇔ ∃xs ps why.
 raw = enc xs ∧ y = edgeD f ps xs why ∧ LIST_REL literalOnlyE xs ps
End
Theorem literal_columnsE:
 ∀xs ps rs0. EVERY (HelpersE$tidy ok) xs ∧
 LIST_REL (λx p. acalls ^sh [x] p) xs ps ∧ LIST_REL retains ps rs0 ⇒
 LIST_REL literalOnlyE xs rs0
Proof
 Induct >> Cases_on ‘ps’ >> Cases_on ‘rs0’ >> simp [literalOnlyE_def] >>
 rpt strip_tac >> fs [retains_def] >> metis_tac [shape_staticE]
QED
Theorem blank_columnsE:
 ∀xs. blanks (LENGTH xs) = enc (MAP (λx. Sym 9) xs) ∧
 LIST_REL literalOnlyE xs (MAP (λx. Sym 9) xs) ∧ prune (MAP (λx. Sym 9) xs) xs = xs
Proof Induct >> simp [literalOnlyE_def,blanks_def,enc_def,prune_def]
QED
Theorem dispatch_safeE:
 HelpersE$uniqueArity sigs ∧ MEM (f,LENGTH xs) sigs ∧ EVERY (HelpersE$legal sigs) h ∧
 EVERY (HelpersE$tidy (HelpersE$bounded sigs h)) xs ∧ acalls ^en [f;enc xs;enc h] y ⇒
 safeEdgeE f (enc xs) y
Proof
 strip_tac >> Cases_on ‘h’
 >- (fs [enc_def] >> ‘y = enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82]’
     by metis_tac [w_unique_call,active_frontier,enc_def] >>
     PURE_REWRITE_TAC [safeEdgeE_def] >> qexistsl_tac [‘xs’,‘MAP (λx. Sym 9) xs’,‘Sym 82’] >>
     simp [edgeD_def,canonical_def,blank_columnsE])
 >> drule shapes_total >> strip_tac >>
 ‘LENGTH ps = LENGTH xs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘EVERY (ancestor f ps) (h'::t)’ by metis_tac [compatible_history] >>
 drule_all AllocationKeysTheory.enter_ok >> strip_tac >>
 ‘y = edgeD f rs' xs why’ by metis_tac [w_unique_call] >>
 simp [safeEdgeE_def] >> metis_tac [literal_columnsE]
QED





open HeapTheory Pure5Theory RetimingTheory;
Definition diagE_def:
 diagE (l:envK) (a:expr) r b ⇔ l=r ∧ a=b
End
Theorem named_selfE:
 certB p p diagE l a l a ⇒ certB p p diagE l (Named i a) l (Named i a)
Proof
 strip_tac >> Cases_on ‘ALOOKUP p i’ >- metis_tac [certB_miss] >> PairCases_on ‘x’ >>
 irule certB_call >> simp [diagE_def]
QED
Theorem selfE:
 ∀a l. certB p p diagE l a l a
Proof
 Induct >> rpt strip_tac >>
 TRY (irule certB_value >> simp [leaf_def] >> CASE_TAC >> simp [] >> NO_TAC) >>
 TRY (FIRST [irule certB_localK,irule certB_seq,irule certB_branch,irule certB_trap,
    irule certB_prim,irule certB_pair,irule certB_view,irule certB_invoke,
    irule certB_enter] >> simp [] >> NO_TAC)
 >- (Cases_on ‘o'’ >> metis_tac [certB_lambda,certB_thunk])
 >> metis_tac [named_selfE,certB_edge]
QED


Theorem diagonal_closedE:
 closedB p p diagE
Proof simp [closedB_def,diagE_def] >> metis_tac [selfE]
QED
Definition orderedEdgeE_def:
 orderedEdgeE f raw y ⇔ ∃xs ps why. raw = enc xs ∧ y = edgeD f ps xs why ∧
 LIST_REL literalOnlyE xs ps ∧
 ∀lower p l. (∀x. lower (quoteD x) = Lit x) ⇒
 specSameOrderedRun (p,p,diagE) (l,l) (MAP (λx. (lower x,lower x)) xs)
     (spineA (MAP lower (prune ps xs))) ps
End
Theorem ordered_columnsE:
 (∀x. lower (quoteD x) = Lit x) ⇒
 ∀xs ps. LIST_REL literalOnlyE xs ps ⇒
 specPrunable (p,p,diagE) ps (MAP (λx. (lower x,lower x)) xs) (l,l)
Proof
 strip_tac >> simp [specPrunable_def,diagonal_closedE] >>
 Induct >> Cases_on ‘ps’ >> simp [literalOnlyE_def,columnA_def] >>
 rpt strip_tac >> rw [selfE] >> fs [staticD_def] >> gvs [] >>
 qexists_tac ‘v’ >> simp [] >> irule pure5_leaf >> simp [leaf_def]
QED
Theorem ordered_mapE:
 ∀ps xs. specPrune ps (MAP (λx. (lower x,lower x)) xs) = spineA (MAP lower (prune ps xs))
Proof
 simp [specPrune_def,MAP_MAP_o,combinTheory.o_DEF] >>
 rpt gen_tac >> AP_TERM_TAC >> map_every qid_spec_tac [‘xs’,‘ps’] >> Induct >> Cases_on ‘xs’ >> simp [prune_def] >> rw []
QED
Theorem ordered_dispatchE:
 safeEdgeE f raw y ⇒ orderedEdgeE f raw y
Proof
 rw [safeEdgeE_def,orderedEdgeE_def] >>
 qexistsl_tac [‘xs’,‘ps’,‘why’] >> simp [] >>
 metis_tac [pruning_preserves_observations,ordered_columnsE,ordered_mapE]
QED
val _=export_theory();


