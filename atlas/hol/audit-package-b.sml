load "GenerateContractTheory";
load "ContractCycleTheory";
load "ContractWorldTheory";
open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Checked6Theory ContractTheory ContractCallTheory
 GenerateContractTheory ContractGraphTheory ContractWorldTheory ContractCycleTheory;
val _=let
 fun ensure b s = if b then () else raise Fail s
 fun inspect thy name =
  let val th=DB.fetch thy name
  in ensure (null (DB.axioms thy) andalso null(hyp th) andalso
       (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))) name; th end
 fun check line = case String.fields (fn c=>c = #"|") line of
   [thy,name,s] =>
    let val expected=Parse.Term [QUOTE ("("^s^"):bool")]
    in if thy="-" then print ("SCHEMA "^name^"\n") else
       (ensure (aconv expected (concl(inspect thy name))) ("statement mismatch "^name);
        print ("PROVED "^name^"\n")) end
   | _ => raise Fail "target fields"
 val f=TextIO.openIn "targets.txt"
 val lines=String.tokens (fn c=> c = #"\n") (TextIO.inputAll f)
 val _=TextIO.closeIn f
 fun extra thy names = app (fn s=>(inspect thy s; print ("PASS "^s^"\n"))) (String.tokens Char.isSpace names)
in ensure (length lines=32) "target count";
 app check lines;
 extra "ContractGraph" "certB_rules certB_ind certB_cases guardedB clientsB graph_observers legacy_closed";
 extra "ContractWorld" "extended_clients";
 extra "ContractCycle" "send_proved headB row_stepB cycle_closed mutual_clients cycle_result two_effects";
 print "PACKAGE B PASS\n" end;
