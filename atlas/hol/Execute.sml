fun unfold info =
 let val (label,ix,xs,body,th)=unfoldEq info
     val av=data xs
     val r=BETA_RULE(INST [“p:program” |-> prog,“i:bool list” |-> ix,“xs:datum list” |-> av,
                           “f:num -> answer” |-> under body] delay_y)
 in (label,ix,xs,body,MP r (GEN n th)) end;
val rules=map unfold paths;
val _=print "UNFOLD OK\n";
val arith = memo Term.compare (fn t=>
 (EVAL THENC intLib.REDUCE_CONV THENC TRY_CONV EVAL THENC REWR_CONV(SYM(SPEC_ALL ret_def))) t);
val eq_y=INST_TYPE [alpha |-> “:datum”] eq_y;
fun prim name t =
 case (name,snd(strip_comb t)) of
   ("ret",_)=>REFL t
 | ("equalD",[x,y])=>
    let val yes=aconv x y
    in MP (INST [xvar |-> x,yvar |-> y] (if yes then CONJUNCT1 eq_y else CONJUNCT2 eq_y))
          (if yes then REFL x else neq x y) end
 | ("headD",[x])=> REWR_CONV(CONJUNCT1 headD_def)t
 | ("tailD",[x])=> REWR_CONV(CONJUNCT1 tailD_def)t
 | ("pairD",[x])=> if cell x then REWR_CONV(CONJUNCT1 pairD_def)t else arith t
 | ("numberD",[x])=> if cell x then FIRST_CONV(map REWR_CONV(CONJUNCTS numberD_def))t else arith t
 | _=> arith t;
val calls=ref 0;
val counted=ref 0;
val fastSeen=ref (NONE : (term list -> thm) option);
val functions=ref ([]:(term * (term list -> thm)) list);
fun invoke i vs = valOf (List.find (fn (k,_)=>aconv i k) (!functions)) |> #2 |> (fn f=>f vs);
fun compile t =
 case decomp t of
  ("bind",[u,k])=>
    let val left=compile u
        val z=genvar “:datum”
        val right=compile(rhs(concl(BETA_CONV(mk_comb(k,z)))))
        val rule=BETA_RULE(INST[“a:num -> answer” |-> under u,“k:num -> callback” |-> under k]bind_y)
    in fn env=>
       let val a=left env
           val b=right ((z |-> valof a)::env)
       in MP (MP (INST ((xvar |-> valof a)::(yvar |-> valof b)::env) rule) a) b end end
 | ("branch",[g,a,b])=>
    let val left=compile a and right=compile b
        val common=[“g:datum” |-> g,“a:num -> answer” |-> under a,“b:num -> answer” |-> under b]
        val (yes,no)=CONJ_PAIR(BETA_RULE(INST common branch_y))
    in fn env=>
       let val guard=subst env g
           val (r,proof)=if aconv guard “Sym 1” then (yes,left env) else (no,right env)
       in MP (MP (INST ((outvar |-> valof proof)::env) r) (REFL guard)) proof end end
 | ("run",[_,_,i,xs,_])=>let val args=elts xs in fn env=>invoke i (map (subst env) args) end
 | (name,_)=>fn env=>
    let val term=subst env t
        val eq=prim name term
    in MP (INST [“a:answer” |-> term,xvar |-> rand(rhs(concl eq))]pure_y) eq end;
fun install (label,ix,vars,body,rule) =
 let val calc=compile body
     fun exec vs=
       let val env=ListPair.mapEq(fn(x,v)=>x |-> v)(vars,vs)
           val _=calls:= !calls+1
           val _=if !calls mod 50000=0 then print("CALLS "^Int.toString(!calls)^" "^label^"\n") else ()
           val _=if label="work" then (counted:= !counted+1;
               if !counted mod 100=0 then print("WORK "^Int.toString(!counted)^"\n") else ()) else ()
           val result=calc env
       in MP (INST ((outvar |-> valof result)::env) rule) result end
     val runner=if label="seen" then (fn vs=>case !fastSeen of NONE=>exec vs | SOME f=>f vs)
         else if mem label ["weight","embed","known","shapeof","pattern","variable","params","instance","accept","growing","material","actuals","split","msg","small"]
              then memo (list_compare Term.compare) exec else exec
 in functions:=(ix,runner)::(!functions) end;
val _=app install rules;
(* Fuse the two projections and the test on a visited definition. The
   shortcuts are derived from the actual code loaded from AtlasReplay. *)
val (_,seenID,params,_,seenRule)=List.nth(rules,4);
val keyV=“key:datum” and otherV=“other:datum” and tailV=“ds:datum” and restV=“fields:datum”;
fun seenGoal ds v= “yields (λn. run atlasOnline n ^seenID [key;^ds] unused) ^v”;
val doneT=“Cell (Cell key fields) ds”;
val diffT=“Cell (Cell other fields) ds”;
fun seenTac ds v =
 let val r=INST [hd params |-> keyV, List.last params |-> ds,outvar |-> v] seenRule
 in match_mp_tac r >> simp [headD_def,tailD_def,bind_ret,equalD_def,truth_def,branch_def] end;
val doneSeen=prove(seenGoal doneT “Sym 1”,seenTac doneT “Sym 1” >> simp[yields_def]);
val noSeen=prove(seenGoal “Nil” “Sym 0”,seenTac “Nil” “Sym 0” >> simp[yields_def]);
val nextSeen=prove(“key ≠ other ⇒ ^(seenGoal tailV outvar) ⇒ ^(seenGoal diffT outvar)”,
  strip_tac >> strip_tac >> seenTac diffT outvar);
val _=fastSeen:=SOME(fn vs=>
 let val key=hd vs
     fun scan ds=if aconv ds “Nil” then INST [keyV |-> key] noSeen
        else let val (row,rest)=parts ds
                 val (other,fields)=parts row
                 val subs=[keyV |-> key,tailV |-> rest,restV |-> fields]
             in if aconv key other then INST subs doneSeen else
               let val prev=scan rest
                   val rule=INST ((otherV |-> other)::(outvar |-> valof prev)::subs) nextSeen
               in MP (MP rule (neq key other)) prev end end
 in scan (List.last vs) end);
fun static th=List.nth(snd(strip_comb(concl th)),4);
fun execute name from target =
 let val _=counted:=0
     val x=static target
     val _=print("EXECUTING "^name^"\n")
     val result=invoke (#2(hd paths)) [static from,x]
     val _=print("RETURNED "^name^"\n")
     val _=if aconv (valof result) (raw name) then () else raise Fail "incorrect IR"
     val _=save_thm(name^"_source_value",result)
 in result end;
