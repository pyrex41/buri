val numL=EVAL “COUNT_LIST 10”;
fun link t = let val tm=“lookup ^t machineU.gfuns”
 in SIMP_CONV (srw_ss()) [runtime,install,primitives,numL,library,expanded,lookup_def,textU,of_string_def] tm end;
val allFns=["fn","cc.collect","cc.select","cons","=","cons?","hd","tl","<","element?","length","not","map","cc.pattern","cc.pats","cc.key","cc.history","cc.path","cc.edges","cc.cover","cc.rows","cc.distinct","cc.verify"];
fun idU name=rhs(concl(EVAL “of_string ^(stringSyntax.fromMLstring name)”));
val links=map (fn n=>(n,link (idU n))) allFns;
fun fetchU n= #2(valOf(List.find (fn (a,b)=>a=n) links));
fun functionU n=let val th=fetchU n in MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] user) th end;
val noStep=prove(“hopsB P c c”,simp [hops]);
val pairRule=Define ‘(pairU (Cell a b)=T) ∧ (pairU _=F)’;
val hdU=Define ‘(headU (Cell a b)=a) ∧ (headU _=Nil)’;
val tlU=Define ‘(tailU (Cell a b)=b) ∧ (tailU _=Nil)’;
val prims=map fetchU ["cons","=","cons?","hd","tl","<"];
val simpP=rulesR@[call,noStep,wire,of_string_def]@prims;
val consU=prove(“callU P (of_string "cons") [wireU x;wireU y] (wireU (Cell x y))”,simp simpP);
val equalU=prove(“callU P (of_string "=") [wireU x;wireU y] (VBool (x=y))”,
 simp (simpP));
val pairTest=prove(“∀x. callU P (of_string "cons?") [wireU x] (VBool (pairU x))”,Cases >> simp (pairRule::simpP));
val hdCall=prove(“∀x. pairU x ⇒ callU P (of_string "hd") [wireU x] (wireU (headU x))”,Cases >> simp (hdU::pairRule::simpP));
val tlCall=prove(“∀x. pairU x ⇒ callU P (of_string "tl") [wireU x] (wireU (tailU x))”,Cases >> simp (tlU::pairRule::simpP));
val lessU=prove(“∀x y:num. callU P (of_string "<") [VNum (NInt (&x));VNum (NInt (&y))] (VBool (x<y))”,simp simpP);
