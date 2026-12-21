val localSlots=map (fn i=>MATCH_MP (slot (numSyntax.term_of_int i)) ready) (List.tabulate(10,I));
val internal=map (SIMP_RULE (srw_ss()) [ops]) localSlots;
val intSimp=rulesR@[call,noStep,wire,stack]@internal;
val cn=prove(“callU P [0] [x;y] (VCons x y)”,simp intSimp);
val eq=prove(“callU P [1] [wireU x;wireU y] (VBool (x=y))”,simp intSimp);
val cp=prove(“∀x. callU P [4] [wireU x] (VBool (pairU x))”,Cases >> simp (short@intSimp));
val hdSlot=prove(“∀x. pairU x ⇒ callU P [2] [wireU x] (wireU (headU x))”,Cases >> simp (short@intSimp));
val tlSlot=prove(“∀x. pairU x ⇒ callU P [3] [wireU x] (wireU (tailU x))”,Cases >> simp (short@intSimp));
val inc=prove(“∀x:num. callU P [6] [VNum (NInt 1);VNum (NInt (&x))] (VNum (NInt (&(SUC x))))”,simp (integerTheory.INT::integerTheory.INT_ADD_COMM::intSimp));
val slots=[cp,eq,hdSlot,tlSlot,cn,inc];
val memSpec=spec “callU P (of_string "element?") [wireU a;wireU b] (VBool (MEM a (argsK b)))”;
fun proveEv rules (asl,w)=let val (_,[p,rho,e,v])=strip_comb w
 val t=derive rules rho e
 val th=EQ_MP (AP_TERM (rator(concl t)) (ASSUME (mk_eq(rand(concl t),v)))) t
 in MATCH_MP_TAC (closeHyp th) (asl,w) end;
fun decideU rules (asl,w)=let val (_, [p,rho,e,v])=strip_comb w
 val (opn,args)=strip_comb e;val _=if same_const opn “EIf” then () else failwith "if";val [a,b,c]=args
 val x=derive rules rho a
 val t= MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ifU) x
 val g=rand(rand(concl x))
 in (MATCH_MP_TAC (closeHyp (UNDISCH (UNDISCH (substU t [("b",b),("c",c),("v",v)])))) >> simp short) (asl,w) end;
val memU=prove(“∀b. callU P (of_string "element?") [wireU a;wireU b] (VBool (MEM a (argsK b)))”,
 simp [of_string_def] >> Induct >> rpt strip_tac >> openU "element?" >> PURE_REWRITE_TAC [memBody] >>
 decideU slots >> simp [argsK_def] >> TRY (decideU slots) >> rpt strip_tac >>
 proveEv (memSpec::slots) >> simp (argsK_def::short) >> metis_tac []);
