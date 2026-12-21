open ClockTheory InlineTheory AtlasReplayTheory alistTheory;
val num = numSyntax.term_of_int;
val n = “depth:num”;
val sn = mk_comb(“SUC”,n);
fun call h args = list_mk_comb(h,args);
fun tuple t = pairSyntax.dest_pair t;
fun data xs = listSyntax.mk_list(xs,“:datum”);
fun headName t = fst(dest_const(fst(strip_comb t)));
fun args t = snd(strip_comb t);
fun rule th xs = MATCH_MP th (LIST_CONJ xs);
fun path i size =
 if size=1 then [] else
 let val h=size div 2 in if i<h then F::path i h else T::path (i-h) (size-h) end;
fun treeC [x] = x
 | treeC xs = let val (l,r)=Lib.split_after (length xs div 2) xs in CONJ (treeC l) (treeC r) end;
(* Keep the tail outside quantifiers during lookup. Matching the full list
   at every step would rebuild quadratic amounts of syntax. *)
val cursor_def = Define ‘cursor (p:functions) (j:num) xs ⇔
   ∀k. j ≤ k ⇒ ALOOKUP p k = ALOOKUP xs k’;
val beginTable = prove(“p = xs ⇒ cursor p 0 xs”,simp [cursor_def]);
val stepTable = prove(“cursor p j ((j,v)::xs) ⇒
  ALOOKUP p j = SOME v ∧ cursor p (SUC j) xs”,PURE_REWRITE_TAC [cursor_def] >> metis_tac [index_step]);
fun getRows def =
 let val p=lhs(concl def)
     val start=MP (INST [“p:functions” |-> p,“xs:functions” |-> rhs(concl def)] beginTable) def
     val step=INST [“p:functions” |-> p] stepTable
     fun go prev acc =
       let val rest=rand(concl prev)
       in if listSyntax.is_nil rest then rev acc else
         let val (a,xs)=listSyntax.dest_cons rest
             val (j,v)=tuple a
             val cur=INST [“j:num” |-> j,“v:num list # expr” |-> v,“xs:functions” |-> xs] step
             val pair=MP cur prev
             val next=CONV_RULE (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV)) (CONJUNCT2 pair)
         in go next (CONJUNCT1 pair::acc) end
       end
 in go start [] end;
val arities = ref ([] : (int*thm) list);
fun arule ar =
 case List.find (fn (a,_) => a=ar) (!arities) of SOME (_,th) => th
 | NONE =>
 let val xs = List.tabulate(ar, fn k => mk_var("d"^Int.toString k,“:datum”))
     val vs = data xs
     val sz = num ar
     val prem = list_mk_forall(xs,“models F n p (ZIP(ps,^vs)) e (f ^vs unused)”)
     val goal = “ALOOKUP p i = SOME (ps,e) ∧ LENGTH ps = ^sz ∧ ^prem ⇒ normal n p i ^sz f”
     val th = prove(goal, strip_tac >> irule normal_body >> qexistsl_tac [‘e’,‘ps’] >>
        simp [] >> rpt strip_tac >> gvs [LENGTH_EQ_NUM_compute])
 in arities:=(ar,th)::(!arities);th end;
val forks = [prove(“forkD l r f (T::bs) = r f bs”,simp [forkD_def]),prove(“forkD l r f (F::bs) = l f bs”,simp [forkD_def])];
fun unfold def t =
  let val th = foldl (fn (a,th) => AP_THM th a) def (args t)
      fun reduce t = if is_comb t andalso is_abs(rator t) then BETA_CONV t
                     else (FIRST_CONV (map REWR_CONV forks) ORELSEC RATOR_CONV reduce) t
  in CONV_RULE (RAND_CONV (REPEATC reduce)) th end;
val basics = [bind_ret,bind_assoc,HD,TL,primA_def,argsK_def,COND_CLAUSES,REFL_CLAUSE];
val norm = PURE_REWRITE_CONV basics;
val lengths = List.tabulate(24,fn i =>
  EVAL (mk_comb(“LENGTH:datum list -> num”,data (List.tabulate(i,fn j=>mk_var("a"^Int.toString j,“:datum”))))));
val normalise = REPEATC (CHANGED_CONV (PURE_REWRITE_CONV (lengths @ basics) THENC DEPTH_CONV BETA_CONV))
fun compare l r =
 let val a=QCONV normalise l and b=QCONV normalise r
 in if aconv (rhs(concl a)) (rhs(concl b)) then TRANS a (SYM b)
    else (print_term(rhs(concl a));print "\nVERSUS\n";print_term(rhs(concl b));raise Fail "body mismatch") end;
fun applyLast th eq = EQ_MP (AP_TERM (rator(concl th)) eq) th;
fun envOf ps xs = rhs(concl (EVAL “ZIP (^ps,^xs)”));
fun captures env lam = EVAL “FILTER (λp. MEM (FST p) (used ^lam)) ^env”;
fun synth p ih strict env body =
 let fun recur e = synth p ih strict env e
     fun leafR th x = INST [“s:bool” |-> strict,“n:num” |-> n,“p:functions” |-> p,
                             “env:envK” |-> env,“x:datum” |-> x] th
     fun lamR lam =
       let val [_,opt,b] = args lam
           val cap = captures env lam
           val x = variant (free_vars env) “actual:datum”
           val moreEnv = listSyntax.mk_cons(pairSyntax.mk_pair(rand opt,x),rhs(concl cap))
           val th = synth p ih strict moreEnv b
       in (cap,GEN x th) end
     fun refAt i = Vector.sub(ih,numSyntax.int_of_term i)
 in case (headName body,args body) of
   ("Lit",[x]) => leafR (CONJUNCT1 leaf) x
 | ("Quoted",[x]) => leafR (CONJUNCT2 leaf) x
 | ("Var",[v]) => INST [“s:bool” |-> strict,“n:num” |-> n,“p:functions” |-> p]
       (MATCH_MP variable (EVAL “ALOOKUP ^env ^v”))
 | ("Prim",[oper,e]) => rule primitive [recur e,EQT_ELIM(EVAL “^oper ≠ SetK”),EQT_ELIM(EVAL “^oper ≠ ValueK”)]
 | ("IfK",es) => rule cond (map recur es)
 | ("SeqK",es) => rule sequence (map recur es)
 | ("More",es) => rule more (map recur es)
 | ("Invoke",[lam,a]) =>
     let val (cap,k)=lamR lam
     in BETA_RULE (HO_MATCH_MP immediate (LIST_CONJ [cap,EQT_ELIM(EVAL “^(rhs(concl cap)) ≠ []”),recur(hd(args a)),k])) end
 | ("Named",[i,a]) =>
     (case args a of [e,rest] =>
       (case args rest of [lam,_] => if headName lam="Lam" then
          let val (cap,k)=lamR lam
          in BETA_RULE (HO_MATCH_MP push (LIST_CONJ [cap,recur e,k,refAt i])) end
         else rule named [recur a,refAt i]
        | _ => rule named [recur a,refAt i])
       | _ => rule named [recur a,refAt i])
 | _ => raise Fail ("unsupported "^headName body)
 end;

fun bridge label deep shallow =
 let val p=lhs(concl deep) and a=lhs(concl shallow)
     val links=getRows deep
     val total=length links
     val _=print("LINKED "^label^" "^Int.toString total^"\n")
     fun info i link =
       let val (ps,e)=tuple(rand(rhs(concl link)))
           val ar=length(fst(listSyntax.dest_list ps))
           val pathT=listSyntax.mk_list(path i total,bool)
           val f=“run ^a ^n ^pathT”
           val ix=num i
           val special=(headName e="SeqK" andalso ar=2 andalso
              headName (List.last(args e))="SeqK" andalso
              headName (hd(args(List.last(args e))))="Invoke")
           val formula=if special then “ready ^n ^p ^ix ^f” else “normal ^n ^p ^ix ^(num ar) ^f”
       in (link,ps,e,ar,special,formula) end
     val rows=Lib.mapi info links
     val rel=defineClosed (label^"_table") (mk_abs(n,concl(treeC (map (fn (_,_,_,_,_,t)=>ASSUME t) rows))))
     val un=RIGHT_BETA(AP_THM rel n)
     val ih=Vector.fromList(CONJUNCTS(EQ_MP un (ASSUME(lhs(concl un)))))
     fun base (link,ps,e,ar,special,goal) =
       let val conv=PURE_REWRITE_CONV [run_def] (subst[n |-> num 0]goal)
           val pr=if special then MATCH_MP ready_zero link else rule normal_zero [link,EVAL “LENGTH ^ps”]
       in EQ_MP (SYM (BETA_RULE conv)) pr handle ex => (print_thm conv; print_thm pr; raise ex) end
     fun step i (link,ps,e,ar,special,goal) =
       let val _=if i mod 250=0 then print ("ROW "^label^" "^Int.toString i^"\n") else ()
           val target=subst[n |-> sn]goal
           val eq=PURE_REWRITE_CONV [CONJUNCT2 run_def] target
           val f=rand(rhs(concl eq))
           val th=PART_MATCH (snd o dest_imp) (if special then ready_body else arule ar) (rhs(concl eq))
           fun body env expr strict wanted =
             let val raw=synth p ih strict env expr
                 val calc=unfold shallow wanted
                 val result=TRANS (compare (rand(concl raw)) (rhs(concl calc))) (SYM calc)
             in applyLast raw result end
           fun normalRow () =
             let val xs=List.tabulate(ar,fn k=>mk_var("d"^Int.toString k,“:datum”))
                 val vs=data xs
                 val zip=EVAL “ZIP (^ps,^vs)”
                 val proof=body (rhs(concl zip)) e F (call f [vs,“unused”])
                 val aligned=CONV_RULE (RATOR_CONV(RATOR_CONV(RAND_CONV(REWR_CONV(SYM zip))))) proof
             in LIST_CONJ[link,EVAL “LENGTH ^ps”,GENL xs aligned] end
           fun callbackRow () =
             let val [u,z]=fst(listSyntax.dest_list ps)
                 val x=“arg:datum” and id=“loc:num” and k=“cb:callback”
                 val raw=synth p ih T “[(^u,^x);(^z,Proc ^id)]” (hd(args e))
                 val pre=rand(concl raw)
                 val calc=unfold shallow (call f [data[x],k])
                 val rhsT=“bind ^pre (λ_. bind (^k ^x) (λ_. ret ^x))”
                 val law=TRANS calc (compare (rhs(concl calc)) rhsT)
             in (INST [“u:num” |-> u,“z:num” |-> z,“pre:expr” |-> hd(args e),“a:datum -> answer” |-> mk_abs(x,pre)] th,LIST_CONJ[link,EQT_ELIM(EVAL “^u ≠ ^z”),GENL[x,id]raw,GENL[x,k]law]) end
           val actual=if special then
                let val (spec,prem)=callbackRow()
                in MP (BETA_RULE spec) prem end
              else MP (INST [“ps:num list” |-> ps,“e:expr” |-> e] th) (normalRow())
       in EQ_MP (SYM eq) actual end
       handle ex => (print ("FAILED "^label^" "^Int.toString i^"\n");raise ex)
     val baseAll=EQ_MP (SYM(INST[n |-> num 0]un)) (treeC(map base rows))
     val nextAll=EQ_MP (SYM(INST[n |-> sn]un)) (treeC(Lib.mapi step rows))
     val induct=MP (SPEC (lhs(concl rel)) numTheory.INDUCTION)
          (CONJ baseAll (GEN n (DISCH (lhs(concl un)) nextAll)))
     val all=closed (GEN n (EQ_MP un (SPEC n induct)))
     val _=save_thm(label^"_machine",all)
     val _=print("BRIDGED "^label^" "^Int.toString total^"\n")
 in Vector.fromList(map (GEN n) (CONJUNCTS (SPEC n all))) end;
