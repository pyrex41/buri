open HolKernel Parse boolLib bossLib DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory WorkProofTheory IssuedTheory ProducingTheory AllocationDataTheory ActiveKeysTheory ActiveSearchTheory AllocationKeysTheory; val _=new_theory "RulesE";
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
open ColumnsETheory;
val [vr,ar,br,pr] = map path ["variable","args","branch","primitive"];
val materialPath=path "material";
Theorem alookup_run:
 ∀vs ps value. binding x vs ps value ⇒ acalls ^vr [x;vs;ps] value
Proof
 ho_match_mp_tac binding_ind >> rpt strip_tac
 >- (‘acalls ^materialPath [enc [Sym 8;z];x] (enc [Sym 8;z])’ by
     (simp [enc_def] >> direct "material") >> pop_assum mp_tac >> simp [enc_def] >> step "variable" 1)
 >- (‘acalls ^materialPath [Sym 9;x] x’ by direct "material" >>
     pop_assum mp_tac >> simp [enc_def] >> step "variable" 1)
 >- (‘acalls ^materialPath [Cell (Sym 86) data;x] (enc [Sym 38;Cell (Sym 86) data;x])’
     by (simp [enc_def] >> direct "material") >> pop_assum mp_tac >> simp [enc_def] >> step "variable" 1) >>
 pop_assum mp_tac >> simp [enc_def] >> step "variable" 1
QED
Definition emitE_def:
 emitE a ns ps h p y c ⇔ acalls ^dr [a;ns;ps;h;p] (Cell y c)
End
Theorem var_proof:
 binding (Sym i) ns ps v ⇒ emitE (Sym i) ns ps h p v (Sym 116)
Proof
 simp [emitE_def] >> disch_then (mp_tac o MATCH_MP alookup_run) >> step "drive" 1
QED
val [ab,eff,ch,sib,pp]=map path ["abstraction","effect-proof","chosen","sibling","prim-proof"];
Theorem lam_proof:
 emitE e (Cell x ns) (Cell (Sym 9) ps) h (Cell (Num 0) p) y c ⇒
 emitE (enc [Sym 167;pol;x;e]) ns ps h p (enc [Sym 167;quoteD (enc [pol;p]);x;y]) (enc [Sym 175;p;pol;c])
Proof
 simp [emitE_def,enc_def] >>
 ‘acalls ^ab [pol;x;p;Cell y c] (Cell (enc [Sym 167;quoteD (enc [pol;p]);x;y]) (enc [Sym 175;p;pol;c]))’ by simp [emit_origin] >>
 pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem effect_proof:
 emitE e ns ps h (Cell (Num 0) p) y c ⇒
 emitE (enc [Sym 43;e]) ns ps h p (enc [Sym 43;y]) (enc [Sym 176;c])
Proof
 simp [emitE_def,enc_def] >>
 ‘acalls ^eff [Cell y c] (Cell (enc [Sym 43;y]) (enc [Sym 176;c]))’ by direct "effect-proof" >>
 pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem yes_proof:
 emitE g ns ps h (Cell (Num 0) p) (enc [Sym 8;Sym 1]) gc ∧
 emitE a ns ps h (Cell (Num 1) p) y c ⇒
 emitE (enc [Sym 15;g;a;dead]) ns ps h p y (enc [Sym 51;gc;c])
Proof
 simp [emitE_def,enc_def] >> strip_tac >>
 ‘acalls ^br [Cell (enc [Sym 8;Sym 1]) gc;a;dead;ns;ps;h;p] (Cell y (enc [Sym 51;gc;c]))’ by
  (‘acalls ^ch [Sym 51;gc;Cell y c] (Cell y (enc [Sym 51;gc;c]))’ by direct "chosen" >>
   pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "branch" 2) >>
 pop_assum mp_tac >> qpat_x_assum ‘acalls _ [g;_;_;_;_] _’ mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Definition emitE_args_def:
 emitE_args a ns ps h p y c ⇔ acalls ^ar [a;ns;ps;h;p] (Cell y c)
End
Theorem nil_proof:
 emitE_args Nil ns ps h p Nil Nil
Proof simp [emitE_args_def] >> direct "args"
QED
Theorem cons_proof:
 emitE a ns ps h (Cell (Num 0) p) y c ∧
 emitE_args rest ns ps h (Cell (Num 1) p) ys cs ⇒
 emitE_args (Cell a rest) ns ps h p (Cell y ys) (Cell c cs)
Proof
 simp [emitE_def,emitE_args_def] >>
 ‘acalls ^sib [Cell y c;Cell ys cs] (Cell (Cell y ys) (Cell c cs))’ by direct "sibling" >>
 pop_assum mp_tac >> MATCH_MP_TAC joinImp >> step "args" 3
QED
Theorem no_proof:
 emitE g ns ps h (Cell (Num 0) p) (enc [Sym 8;Sym 0]) gc ∧
 emitE a ns ps h (Cell (Num 2) p) y c ⇒
 emitE (enc [Sym 15;g;dead;a]) ns ps h p y (enc [Sym 52;gc;c])
Proof
 simp [emitE_def,enc_def] >> strip_tac >>
 ‘acalls ^br [Cell (enc [Sym 8;Sym 0]) gc;dead;a;ns;ps;h;p] (Cell y (enc [Sym 52;gc;c]))’ by
  (‘acalls ^ch [Sym 52;gc;Cell y c] (Cell y (enc [Sym 52;gc;c]))’ by direct "chosen" >>
   pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "branch" 2) >>
 pop_assum mp_tac >> qpat_x_assum ‘acalls _ [g;_;_;_;_] _’ mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
val [vr,ar,br,pr,pp,cp0,ud]=map path ["variable","args","branch","primitive","prim-proof","call-proof","undecided"];
Theorem call_proof:
 emitE_args args vs ps h p xs cs ∧ acalls ^ent [name;xs;h] y ⇒
 emitE (Cell (Sym 5) (Cell name args)) vs ps h p y (Cell (Sym 121) cs)
Proof
 simp [emitE_args_def,emitE_def] >> strip_tac >>
 ‘acalls ^cp0 [name;Cell xs cs;h] (Cell y (Cell (Sym 121) cs))’ by
 (pop_assum mp_tac >> step "call-proof" 1) >>
 pop_assum mp_tac >> qpat_x_assum ‘acalls ^ar _ _’ mp_tac >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem op_proof:
 tag ≠ Sym 8 ∧ tag ≠ Sym 167 ∧ tag ≠ Sym 43 ∧ tag ≠ Sym 15 ∧ tag ≠ Sym 5 ∧
 emitE_args args vs ps h p xs cs ∧ acalls ^pr [tag;xs] y ⇒
 emitE (Cell tag args) vs ps h p y (Cell tag cs)
Proof
 simp [emitE_args_def,emitE_def] >> strip_tac >>
 ‘acalls ^pp [tag;Cell xs cs] (Cell y (Cell tag cs))’ by
 (pop_assum mp_tac >> step "prim-proof" 1) >>
 pop_assum mp_tac >> qpat_x_assum ‘acalls ^ar _ _’ mp_tac >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem open_proof:
 emitE g ns ps h (Cell (Num 0) p) guard gc ∧
 guard ≠ enc [Sym 8;Sym 1] ∧ guard ≠ enc [Sym 8;Sym 0] ∧
 emitE a ns ps h (Cell (Num 1) p) y c ∧
 emitE e ns ps h (Cell (Num 2) p) z d ⇒
 emitE (enc [Sym 15;g;a;e]) ns ps h p (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d])
Proof
 simp [emitE_def,enc_def] >> strip_tac >>
 ‘acalls ^br [Cell guard gc;a;e;ns;ps;h;p] (Cell (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d]))’ by
  (‘acalls ^ud [Cell guard gc;Cell y c;Cell z d] (Cell (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d]))’ by direct "undecided" >>
   pop_assum mp_tac >> pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >>
   MATCH_MP_TAC joinImp >> MATCH_MP_TAC joinImp >> step "branch" 3) >>
 pop_assum mp_tac >> qpat_x_assum ‘acalls _ [g;_;_;_;_] _’ mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Inductive deriveE:
[~quote:] deriveE F (enc [Sym 8;z]) vs ps h p (enc [Sym 8;z]) (Sym 166)
[~variable:] acalls ^vr [Sym i;vs;ps] y ⇒ deriveE F (Sym i) vs ps h p y (Sym 116)
[~lambda:] deriveE F e (Cell x vs) (Cell (Sym 9) ps) h (Cell (Num 0) p) y c ⇒
 deriveE F (enc [Sym 167;pol;x;e]) vs ps h p (enc [Sym 167;quoteD (enc [pol;p]);x;y]) (enc [Sym 175;p;pol;c])
[~perform:] deriveE F e vs ps h (Cell (Num 0) p) y c ⇒
 deriveE F (enc [Sym 43;e]) vs ps h p (enc [Sym 43;y]) (enc [Sym 176;c])
[~yes:] deriveE F g vs ps h (Cell (Num 0) p) (enc [Sym 8;Sym 1]) gc ∧
 deriveE F t vs ps h (Cell (Num 1) p) y c ⇒
 deriveE F (enc [Sym 15;g;t;e]) vs ps h p y (enc [Sym 51;gc;c])
[~no:] deriveE F g vs ps h (Cell (Num 0) p) (enc [Sym 8;Sym 0]) gc ∧
 deriveE F e vs ps h (Cell (Num 2) p) y c ⇒
 deriveE F (enc [Sym 15;g;t;e]) vs ps h p y (enc [Sym 52;gc;c])
[~open:] deriveE F g vs ps h (Cell (Num 0) p) guard gc ∧
 guard ≠ enc [Sym 8;Sym 1] ∧ guard ≠ enc [Sym 8;Sym 0] ∧
 deriveE F t vs ps h (Cell (Num 1) p) y c ∧ deriveE F e vs ps h (Cell (Num 2) p) z d ⇒
 deriveE F (enc [Sym 15;g;t;e]) vs ps h p (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d])
[~enter:] deriveE T args vs ps h p xs cs ∧ acalls ^ent [name;xs;h] y ∧ orderedEdgeE name xs y ⇒
 deriveE F (Cell (Sym 5) (Cell name args)) vs ps h p y (Cell (Sym 121) cs)
[~prim:] tag ≠ Sym 8 ∧ tag ≠ Sym 167 ∧ tag ≠ Sym 43 ∧ tag ≠ Sym 15 ∧ tag ≠ Sym 5 ∧
 deriveE T args vs ps h p xs cs ∧ acalls ^pr [tag;xs] y ⇒
 deriveE F (Cell tag args) vs ps h p y (Cell tag cs)
[~nil:] deriveE T Nil vs ps h p Nil Nil
[~cons:] deriveE F x vs ps h (Cell (Num 0) p) y c ∧ deriveE T args vs ps h (Cell (Num 1) p) xs cs ⇒
 deriveE T (Cell x args) vs ps h p (Cell y xs) (Cell c cs)
End
Theorem replay_valid:
 ∀m x vs ps h p y c. deriveE m x vs ps h p y c ⇒
 (if m then emitE_args else emitE) x vs ps h p y c
Proof
 ho_match_mp_tac deriveE_ind >> simp [] >> rpt strip_tac
 >- (simp [emitE_def,enc_def] >> direct "drive")
 >- (pop_assum mp_tac >> simp [emitE_def] >> step "drive" 1)
 >- metis_tac [lam_proof]
 >- metis_tac [effect_proof]
 >- metis_tac [yes_proof]
 >- metis_tac [no_proof]
 >- metis_tac [open_proof]
 >- metis_tac [call_proof]
 >- metis_tac [op_proof]
 >- metis_tac [nil_proof]
 >> metis_tac [cons_proof]
QED
val _=export_theory();
