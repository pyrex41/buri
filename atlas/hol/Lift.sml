open HolKernel Parse boolLib bossLib SpecializeTheory MachineTheory ClockTheory
     InlineTheory GenerateTheory LinkTheory PipelineTheory AtlasReplayTheory BridgeTheory;
fun sealed th =
  if null(hyp th) andalso null(free_vars(concl th)) andalso
     (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th)) then th
  else raise Fail "unsealed result";
fun args t = snd(strip_comb t);
fun machine m =
 let val depth=“depth:num”
 in GEN depth (List.last(CONJUNCTS(SPEC depth m))) end;
val f2machine = machine compiler_machine;
val f3machine = machine generator_machine;
fun emitStage label bridge sound result =
 let val [_,p,i,_,_]=args(#2(dest_forall(concl bridge)))
     val (_,eq)=strip_forall(concl sound)
     val [prog,_,path,_,_]=args(lhs eq)
     val [src,_,srcpath,ss,_]=args(rhs eq)
     val actual=List.nth(args(#2(dest_abs(hd(args(concl result))))),3)
     val input=List.last(fst(listSyntax.dest_list actual))
     val value=rand(concl result)
     val inst=INST [“p:functions” |-> p,“i:num” |-> i,“prog:program” |-> prog,
       “path:bool list” |-> path,“src:program” |-> src,“srcpath:bool list” |-> srcpath,
       “s:datum” |-> hd(fst(listSyntax.dest_list ss)),“x:datum” |-> input,“v:datum” |-> value] run_stage
     val execution=MP (MP (MP inst bridge) sound) result
     val goal=list_mk_comb(“emits”,[p,i,input,value])
     val exact=sealed(EQ_MP (SYM(REWR_CONV emits_def goal)) execution)
     val _=save_thm(label^"_emitted",exact)
 in print("EMITTED "^label^"\n"); exact end;
