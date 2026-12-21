open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
 ClockTheory InlineTheory GateTheory PublishTheory AtlasReplayTheory BridgeTheory;
val _=new_theory "Release";
fun dispatch machine path =
 let val depth=“depth:num”
     val rows=CONJUNCTS (SPEC depth machine)
     fun matches th = aconv (rand (rand (concl th))) path
 in GEN depth (valOf (List.find matches rows)) end;
fun admit (label,source) =
 let val cert=DB.fetch "AtlasReplay" (label^"_accepted")
     val target=DB.fetch "Bridge" (label^"_machine")
     val [_,_,u,v,_,_]=snd(strip_comb(concl cert))
     val result=MATCH_MP publish_graph
         (LIST_CONJ [dispatch source u,dispatch target v,cert])
     val _=save_thm(label^"_admitted",result)
 in print ("ADMIT "^label^"\n") end;
val _=app admit [("generator",online_machine),("compiler",online_machine)];
fun profile (p,n) = List.app (fn i=>admit(p^"_"^Int.toString(i+1),system_machine))
  (List.tabulate(n,I));
val _=app profile [("fast",3),("compat",3),("hosts",3),("five",5),("seven",7)];
val _=export_theory();
