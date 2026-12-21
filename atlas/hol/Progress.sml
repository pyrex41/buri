open MeasureTheory RawTheory arithmeticTheory;
val eqs=map unfoldEq paths;
fun entry name=valOf(List.find (fn (s,_,_,_,_)=>s=name) eqs);
fun path s= #2(entry s);
fun eqn s= #5(entry s);
val sp=path "split";
Theorem split_down:
 returns (λn. run atlasOnline n ^sp [x] unused) z ⇒ down (mass x) z
Proof
 simp [returns_def] >> strip_tac >>
 first_x_assum (qspec_then ‘SUC b’ mp_tac) >>
 Cases_on ‘x’ >> simp [eqn "split",equalD_def,truth_def,headD_def,tailD_def,pairD_def,
   bind_ret,branch_def,bind_def,ret_def,fail_def,down_def]  >- (rw [] >> gvs []) >>
 Cases_on ‘d = Sym 86’ >> simp [] >- (rw [] >> gvs [mass_def] >> decide_tac) >>
 Cases_on ‘d0’ >> simp [headD_def,bind_def,ret_def,fail_def] >>
 Cases_on ‘d'’ >> simp [headD_def,tailD_def,pairD_def,bind_def,ret_def,fail_def] >>
 rw [] >> gvs [mass_def] >> decide_tac
QED
val join = MATCH_MP (prove(“(a ⇒ b ⇒ c) ⇒ a ∧ b ⇒ c”,metis_tac []));
fun saveFact th = FIRST [
  (FIRST (map (fn r=>STRIP_ASSUME_TAC (MATCH_MP r th) handle HOL_ERR _=>NO_TAC)
    [CONJUNCT1 projections,CONJUNCT2 projections,split_down])),ALL_TAC];
fun takeStep leaf (asl,goal) =
 let val (clk,body)=dest_abs(rand goal) handle ex=>(print_term goal;raise ex)
     val (name,vs)=decomp body
     fun under t=mk_abs(clk,t)
     val auto=takeStep leaf
     fun both th = MATCH_MP_TAC (join (BETA_RULE th)) >> conj_tac
 in (case (name,vs) of
   ("bind",[u,k])=>
      (both (INST [“f:num -> answer” |-> under u,“k:num -> callback” |-> under k] stable_bind)
       >- auto >> gen_tac >> disch_then saveFact >> auto)
 | ("branch",[x,u,v])=>
      (both (INST [“x:datum”|->x,“f:num -> answer”|->under u,“g:num -> answer”|->under v] stable_branch) >> auto)
 | ("run",_)=>leaf
 | _=> (irule constant >> simp [prim_done])) (asl,goal) end;
fun bodyProof s leaf (asl,goal) =
 let val (clk,raw)=dest_abs(rand goal)
     val call=subst [clk|->n] raw
     val eq=REWR_CONV (eqn s) (subst [n|->“SUC ^n”] call)
     val th=MP (BETA_RULE(INST [“f:num -> answer”|->under call,
           “g:num -> answer”|->under(rhs(concl eq))] shift)) (GEN n eq)
 in (MATCH_MP_TAC th >> takeStep leaf) (asl,goal) end;
fun goalOf label =
 let val (_,ix,xs,_,_)=entry label
 in list_mk_forall(xs,“settled (λclock. run atlasOnline clock ^ix ^(data xs) unused)”) end;
val saved=ref ([]:thm list);
fun register label th = let val checked=save_thm((if label="clamp-weight" then "clamp_weight" else label)^"_settles",th)
 in saved:=checked::(!saved) end;
fun knownLeaf goal = FIRST (map MATCH_ACCEPT_TAC (!saved)) goal;
fun simple s = (print ("proving "^s^"\n"); register s
 (prove(goalOf s,rpt gen_tac >> bodyProof s knownLeaf)));
val _=app simple ["clamp-weight","known","material","split","rising","small","arithmetic","unary","binary","project","primitive"];



fun arglist tm = elts (List.nth(#2(decomp(#2(dest_abs(rand tm)))),3));
fun inductGoal label j =
 let val (xs,concl)=strip_forall(goalOf label)
     val a=List.nth(xs,j)
 in mk_forall(“m:num”,list_mk_forall(xs,“mass ^a = (m:num) ⇒ ^concl”)) end;
fun descend pick j (asl,goal) =
 let val xs=arglist goal
     val v=List.nth(xs,j)
     val ih=ASSUME (valOf(List.find is_forall asl))
     val sp=SPEC “mass ^v” ih
     val (cond,body)=dest_imp(concl sp)
     val r=MP sp (ASSUME cond)
     val ans=MP (SPECL xs (pick r)) (REFL “mass ^v”)
 in (MATCH_MP_TAC (DISCH cond ans) >> gvs [down_def,mass_def] >> decide_tac) (asl,goal) end;
val smaller=descend I;
fun conclude label j th =
 let val xs= #1(strip_forall(goalOf label))
     val t=“mass ^(List.nth(xs,j))”
 in register label (GENL xs (MP (SPECL (t::xs) th) (REFL t))) end;
fun single (label,j) =
 let val _=print ("induct "^label^"\n")
     val th=prove(inductGoal label j,
       ho_match_mp_tac COMPLETE_INDUCTION >> gen_tac >> strip_tac >>
       rpt gen_tac >> strip_tac >> bodyProof label (knownLeaf ORELSE smaller j))
 in conclude label j th end;
val _=app single [("weight",0),("embed",1),("holes",0),("variable",1),
 ("params",0),("room",0),("seen",1),("shapeof",0),("pattern",0),("actuals",1)];
val _=app simple ["fold","growing"];
val _=app single [("embeds",0),("whistle",2)];

(* Inline only the non-recursive half of each mutual call. In msg the
   result of split need not fit inside the input. Its two fields do. *)
fun mutual (label,helper) =
 let val goal=inductGoal label 0
     val tac=bodyProof label (knownLeaf ORELSE bodyProof helper (knownLeaf ORELSE smaller 0))
     val _=print("mutual "^label^"\n")
     val th=prove(goal,ho_match_mp_tac COMPLETE_INDUCTION >> gen_tac >>
       strip_tac >> rpt gen_tac >> strip_tac >> tac)
 in conclude label 0 th; simple helper end;
val _=mutual ("msg","couple");
val _=mutual ("accept","agree");
val _=app single [("instance",0),("matches",2),("generalize",0)];
val _=app simple ["widen","decide","enter"];


(* The expression and its argument spine are measured together. *)
fun pairProof first second helper =
 let val m=“m:num”
     fun prop name = snd(dest_forall(inductGoal name 0))
     val joint=mk_forall(m,mk_conj(prop first,prop second))
     val lower=knownLeaf ORELSE descend CONJUNCT1 0 ORELSE descend CONJUNCT2 0
     val leaf=case helper of NONE=>lower | SOME h=>lower ORELSE bodyProof h lower
     fun go label=rpt gen_tac >> strip_tac >> bodyProof label leaf
     val th=prove(joint,ho_match_mp_tac COMPLETE_INDUCTION >> gen_tac >> strip_tac >>
       conj_tac >- go first >> go second)
     val (l,r)=CONJ_PAIR(SPEC m th)
 in conclude first 0 (GEN m l); conclude second 0 (GEN m r) end;
val _=pairProof "collect" "gather" NONE;
val _=pairProof "drive" "args" (SOME "branch");
val _=simple "branch";
val _=single ("select",0);
val _=if length (!saved)=41 then () else raise Fail "missing helper";

val _=export_theory();
