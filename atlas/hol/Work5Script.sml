open AgendaTheory IssuedTheory AllocationDataTheory AllocationKeysTheory ProducingTheory FlexRowsTheory DialogTheory HeapTheory HolKernel Parse boolLib bossLib WitnessDataTheory DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory; val _=new_theory "Work5";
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
Theorem w_empty_work:
 acalls ^wk [p;Nil;ds] ds
Proof
 simp [acalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute "work"
QED
Theorem w_expand_work:
 acalls ^sn [k;ds] (Sym 0) ∧ acalls ^rm [p;h] (truth c) ∧
 acalls ^sl [p;k;if c then Cell k h else Nil] row ∧
 acalls ^psh [p;k;h;todo;ds;row] v ⇒
 acalls ^wk [p;Cell (Cell k (Cell h Nil)) todo;ds] v
Proof Cases_on ‘c’ >> simp [truth_def] >> step "work" 4
QED
Theorem w_main_run:
 acalls ^st [p;rootKey s] v ⇒ acalls ^mn [p;s] v
Proof simp [rootKey_def,enc_def] >> step "main" 1
QED
Theorem w_scan_run:
 ∀mode e ks. scan mode e ks ⇒ ∀h todo.
 acalls (if mode then ^ga else ^cl) [e;h;todo] (pushes h ks todo)
Proof
 ho_match_mp_tac scan_ind >> simp [pushes_def,pushes_append] >> rpt strip_tac
 >- direct "collect"
 >- direct "collect"
 >- (first_x_assum (qspecl_then [‘h’,‘todo’] mp_tac) >> step "collect" 1)
 >- (first_x_assum (qspecl_then [‘h’,‘todo’] mp_tac) >> step "collect" 1)
 >- (qpat_x_assum ‘∀h todo. _’ (qspecl_then [‘h’,‘todo’] mp_tac) >> step "collect" 1)
 >- direct "gather" >>
 qpat_x_assum ‘∀h todo. acalls _ [e';_;_] _’ (qspecl_then [‘h’,‘pushes h ks todo’] mp_tac) >>
 qpat_x_assum ‘∀h todo. acalls _ [e;_;_] _’ (qspecl_then [‘h’,‘todo’] mp_tac) >>
 MATCH_MP_TAC joinImp >> step "gather" 2
QED
Theorem w_unique_call:
 acalls path xs u ∧ acalls path xs v ⇒ u = v
Proof
 simp [acalls_def,yields_def] >> strip_tac >>
 ‘b ≤ b+b' ∧ b' ≤ b+b'’ by decide_tac >>
 ‘ret u = ret v’ by metis_tac [] >> fs [ret_def]
QED
val [cert,fin,bd,pf] = map path ["certify","finish","bodies","proofs"];
Theorem split_bundle:
 ∀ds rs cs. bundle ds rs cs ⇒
 acalls ^bd [ds] rs ∧ acalls ^pf [ds] cs
Proof
 ho_match_mp_tac bundle_ind >> simp [item_def,rowD_def,enc_def] >> rpt strip_tac
 >- direct "bodies"
 >- direct "proofs"
 >- (qpat_x_assum ‘acalls ^bd _ _’ mp_tac >> step "bodies" 1)
 >> pop_assum mp_tac >> step "proofs" 1
QED
Theorem finish_bundle:
 bundle ds rs cs ⇒ acalls ^fin [key;ds] (enc [key;rs;cs])
Proof disch_then (mp_tac o MATCH_MP split_bundle) >> simp [enc_def] >> step "finish" 2
QED
Theorem finish_exact:
 bundle ds rs cs ⇒
 (acalls ^fin [key;ds] v ⇔ v = enc [key;rs;cs])
Proof metis_tac [finish_bundle,w_unique_call]
QED
Theorem run_start:
 acalls ^wk [prog;enc [enc [key;Nil]];Nil] ds ∧
 acalls ^fin [key;ds] v ⇒ acalls ^st [prog;key] v
Proof simp [enc_def] >> step "start" 2
QED
Theorem w_skip_work:
 acalls ^sn [k;ds] (Sym 1) ∧ acalls ^wk [p;todo;ds] v ⇒
 acalls ^wk [p;Cell (Cell k (Cell h Nil)) todo;ds] v
Proof
 simp [acalls_def,yields_def] >> strip_tac >> qexists_tac ‘SUC (b+b')’ >>
 Cases >> execute "work" >> strip_tac >> ‘b ≤ n ∧ b' ≤ n’ by decide_tac >> simp sim
QED
Theorem w_push_work:
 acalls ^cl [e;Cell k h;todo] more ∧ acalls ^wk [p;more;Cell (item k ps e c) ds] v ⇒
 acalls ^psh [p;k;h;todo;ds;item k ps e c] v
Proof simp [item_def,enc_def] >> step "push" 2
QED
Theorem w_room_run:
 ∀p h. acalls ^rm [enc p;enc h] (truth (LENGTH h < LENGTH p))
Proof
 Induct >> Cases_on ‘h’ >> simp [enc_def,truth_def] >>
 TRY (simp [acalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute "room" >> NO_TAC) >>
 gen_tac >> first_x_assum (qspec_then ‘t’ mp_tac) >> simp [truth_def] >> step "room" 1
QED
Definition records5_def:
 (records5 f g d [] = Nil) ∧
 (records5 f g d ((k,h)::ds) = Cell (item k (f k h) (g k h) (d k h)) (records5 f g d ds))
End
Theorem w_seen_run:
 ∀ds. acalls ^sn [k;records5 f g d ds] (truth (MEM k (MAP FST ds)))
Proof
 Induct >- (simp [records5_def,truth_def] >> direct "seen") >>
 gen_tac >> PairCases_on ‘h’ >> Cases_on ‘k = h0’ >>
 simp [records5_def,item_def,enc_def,truth_def] >- direct "seen" >>
 qpat_x_assum ‘acalls _ _ _’ mp_tac >> simp [truth_def] >> step "seen" 1
QED
Theorem w_collect_run:
 scan F e (next k h) ⇒
 acalls ^cl [e;Cell k (enc h);tasks todo] (tasks (children next k h ++ todo))
Proof
 strip_tac >> drule w_scan_run >> disch_then (qspecl_then [‘Cell k (enc h)’,‘tasks todo’] mp_tac) >> simp [pushes_tasks,children_def]
QED
open pred_setTheory;
Definition local5_def:
 local5 p next a f g d ⇔ closed next a ∧
 ∀k h. (k,h) ∈ a ⇒
   acalls ^sl [enc p;k;if LENGTH h < LENGTH p then Cell k (enc h) else Nil]
        (item k (f k h) (g k h) (d k h)) ∧
   scan F (g k h) (next k h)
End
Theorem w_visit_run:
 local5 p next a f g d ⇒
 ∀todo ds out. visit next todo ds out ⇒ set todo ⊆ a ⇒
 acalls ^wk [enc p;tasks todo;records5 f g d ds] (records5 f g d out)
Proof
 strip_tac >> ho_match_mp_tac visit_ind >> simp [tasks_def,records5_def,w_empty_work,INSERT_SUBSET] >>
 rpt strip_tac
 >- (irule w_skip_work >> fs [] >>
     mp_tac (Q.SPEC ‘ds’ (INST_TYPE [alpha |-> “:datum list”] w_seen_run)) >> simp [truth_def]) >>
 ‘set (children next k h ++ todo) ⊆ a’ by
 (fs [local5_def,closed_def,children_def,SUBSET_DEF,MEM_MAP] >> rw [] >> metis_tac []) >>
 fs [local5_def] >>
 irule w_expand_work >> conj_tac
 >- (mp_tac (Q.SPEC ‘ds’ (INST_TYPE [alpha |-> “:datum list”] w_seen_run)) >> simp [truth_def]) >>
 qexistsl_tac [‘LENGTH h < LENGTH p’,‘item k (f k h) (g k h) (d k h)’] >>
 first_x_assum (qspecl_then [‘k’,‘h’] mp_tac) >> simp [] >> strip_tac >> simp [w_room_run] >>
 irule w_push_work >> qexists_tac ‘tasks (children next k h ++ todo)’ >> simp [records5_def] >>
 fs [records5_def] >> metis_tac [w_collect_run]
QED
Definition certs5_def:
 (certs5 d [] = Nil) ∧ (certs5 d ((k,h)::ds) = Cell (d k h) (certs5 d ds))
End
Theorem work_bundle:
 ∀ds. bundle (records5 f g d ds) (recordsD f g ds) (certs5 d ds)
Proof
 Induct >> simp [records5_def,recordsD_def,certs5_def,bundle_empty] >>
 gen_tac >> PairCases_on ‘h’ >> simp [records5_def,recordsD_def,certs5_def,bundle_add]
QED
Theorem reachable_rows:
 closed next a ⇒ ∀todo ds out. visit next todo ds out ⇒
 set todo ⊆ a ∧ set ds ⊆ a ⇒ set out ⊆ a
Proof
 strip_tac >> ho_match_mp_tac visit_ind >> simp [INSERT_SUBSET] >>
 rpt strip_tac >> first_x_assum irule >> simp [INSERT_SUBSET] >>
 fs [closed_def,children_def,SUBSET_DEF,MEM_MAP] >> rw [] >> metis_tac []
QED
Theorem online_bundle:
 local5 p next a f g d ∧ (rootKey s,[]) ∈ a ∧ frontier_keys p next sigs ⇒
 ∃out. (∀z. acalls ^mn [enc p;s] z ⇔
           z = enc [rootKey s;recordsD f g out;certs5 d out]) ∧
 set out ⊆ a ∧ ALL_DISTINCT (MAP FST out) ∧ MEM (rootKey s) (MAP FST out) ∧
 ∀k h. MEM (k,h) out ⇒ set (next k h) ⊆ set (MAP FST out)
Proof
 strip_tac >>
 ‘∃out. visit next [(rootKey s,[])] [] out’ by
 (irule termination >> qexistsl_tac [‘LENGTH p’,‘set (MAP (UNCURRY canonical) sigs)’] >>
  fs [frontier_keys_def] >> metis_tac []) >>
 ‘set out ⊆ a’ by
  (‘closed next a’ by fs [local5_def] >> drule reachable_rows >> disch_then (qspecl_then [‘[(rootKey s,[])]’,‘[]’,‘out’] mp_tac) >>
   simp [INSERT_SUBSET]) >>
 qexists_tac ‘out’ >> imp_res_tac visit_closed >> fs [INSERT_SUBSET] >>
 ‘acalls ^mn [enc p;s] (enc [rootKey s;recordsD f g out;certs5 d out])’ by
 (irule w_main_run >> irule run_start >> qexists_tac ‘records5 f g d out’ >>
  reverse conj_tac >- metis_tac [work_bundle,finish_bundle] >>
  drule w_visit_run >> disch_then (qspecl_then [‘[(rootKey s,[])]’,‘[]’,‘out’] mp_tac) >>
  simp [records5_def,INSERT_SUBSET,tasks_def,enc_def]) >>
 metis_tac [w_unique_call]
QED
val _=export_theory();
