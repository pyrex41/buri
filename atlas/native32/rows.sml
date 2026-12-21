val selectedCall=flat (REWRITE_RULE [appU] (Q.INST [‘v’|->‘pickU p k h’] selectU));
val edgeSpec=flat (Q.INST [‘v’|->‘edgesU y’] collectU);
val rowSpec=spec “callU P (of_string "cc.rows")
 [wireU p;wireU root;wireU keys;wireU r;wireU d;wireU w;VBool seen]
 (VBool (sc_rows p root keys r d w seen))”;
fun selectRule [a,b,c]=let
 val x=rand(rand(concl a)) and y=rand(rand(concl b)) and z=rand(rand(concl c))
 val ac=ASSUME “acalls [F;F;F;T;T;F] [^x;^y;^z] (pickU ^x ^y ^z)”
 in MATCH_MP selectedCall (CONJ ac (CONJ a (CONJ b c))) end;
val rowCalc=computeWith (deriveWith selectRule) "cc.rows" “[wireU p;wireU root;wireU keys;wireU r;wireU d;wireU w;VBool seen]”
 [rowSpec,flat keyU,flat histU,flat pathU,flat coverU,edgeSpec];
