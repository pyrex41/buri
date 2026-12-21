open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open SourceDTheory OriginDTheory RawTheory;
val _=new_theory "WitnessD";
val input=TextIO.openIn "origins.data";
val rows=String.tokens (fn c=>c = #"\n") (TextIO.inputAll input);
val _=TextIO.closeIn input;
fun checkRow s =
 let val [z,u,v]=map (fn str=>Parse.typedTerm [QUOTE str] “:datum”)
      (String.fields (fn c=>c = #"|") s)
     val goal=“liveD NodeD ^v ≠ [] ∧ checkedD ^z ^u ^v”
 in if not (null (free_vars goal)) then raise Fail "open data"
    else prove(goal,EVAL_TAC) handle HOL_ERR _ => raise Fail "invalid origin witness"
 end;
val _=if length rows=22 then () else raise Fail "live skeleton count";
val _=save_thm("artifact_origins",LIST_CONJ (map checkRow rows));
val _=export_theory();
