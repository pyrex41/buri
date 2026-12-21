val get=Define ‘(getR [] i a=ESym [i]) ∧
 (getR (x::xs) i a=if i=x then ECall [2] [a] else getR xs i (ECall [3] [a]))’;
val getOK=prove(
 “∀ps xs a. readyR P s ∧ LENGTH ps=LENGTH (argsK xs) ∧ goesB P s rho a (wireB xs) ⇒
 goesB P s rho (getR ps i a) (wireB (case ALOOKUP (ZIP (ps,argsK xs)) i of SOME v=>v | NONE=>Sym i))”,
 Induct >- (simp [get,wire,goes] >> rpt strip_tac >> irule oneB >> simp [next_def,eval_move_def]) >>
 rpt gen_tac >> Cases_on ‘xs’ >> simp [argsK_def,get,ALOOKUP_def] >> rw [] >>
 metis_tac [headR,tailR]);
val supported=Define ‘
 (safeR (Lit x)=T) ∧ (safeR (Quoted x)=T) ∧ (safeR (Var x)=T) ∧
 (safeR (IfK g a b) ⇔ safeR g ∧ safeR a ∧ safeR b) ∧
 (safeR (More a b) ⇔ safeR a ∧ safeR b) ∧
 (safeR (Named i a) ⇔ safeR a) ∧
 (safeR (Prim opn a) ⇔ (unaryR opn ∨ binaryR opn) ∧ safeR a) ∧
 (safeR _=F)’;
val lowering=Define ‘
 (emitR ps (Lit v)=litB v) ∧ (emitR ps (Quoted v)=litB v) ∧
 (emitR ps (Var x)=getR ps x (EVar [0])) ∧
 (emitR ps (More a b)=ECall [0] [emitR ps a;emitR ps b]) ∧
 (emitR ps (IfK g a b)=EIf (ECall [1] [emitR ps g;ESym [1]]) (emitR ps a) (emitR ps b)) ∧
 (emitR ps (Named f a)=ECall [10;f] [emitR ps a]) ∧
 (emitR ps (Prim opn a)=emitPrimR opn (emitR ps a))’;
val table=Define ‘tableR prog=MAP (λ(f,ps,b). ([10:num;f],FUser [[0]] (emitR ps b))) prog’;
val install=Define ‘installR ks prog=storeB with gfuns:=builtinsR ++ (([11],FUser [[0]] (checkEdgesR ks))::tableR prog)’;
val installed=prove(
 “P.stack_limit=NONE ⇒ readyR P (installR ks prog)”,
 simp [env,install,primitives] >> rpt strip_tac >>
 ‘i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9’ by decide_tac >>
 gvs [lookup_def,text_eqb_def,EVAL “COUNT_LIST 10”]);
val linked=prove(
 “∀prog. ALOOKUP prog f=SOME (ps,b) ⇒
 lookup [10;f] (installR ks prog).gfuns=SOME (FUser [[0]] (emitR ps b))”,
 simp [install,primitives,EVAL “COUNT_LIST 10”,lookup_def,text_eqb_def] >>
 Induct >> simp [table,ALOOKUP_def] >> gen_tac >> PairCases_on ‘h’ >>
 simp [ALOOKUP_def,lookup_def,text_eqb_def] >> rw [] >> gvs [table]);
val safeTable=Define ‘okR prog ⇔ EVERY (λ(f,ps,e). safeR e) (prog:functions)’;
val okBody=prove(
 “okR prog ∧ ALOOKUP prog f=SOME (ps,b) ⇒ safeR b”,
 simp [safeTable,EVERY_MEM] >> strip_tac >> first_x_assum (qspec_then ‘(f,ps,b)’ mp_tac) >> simp [] >> metis_tac [ALOOKUP_MEM]);
val allSafe=prove(“okR (srcJ sourceO specSelf)”,PURE_REWRITE_TAC [specSelf_def,srcJ_def,decodeE] >> EVAL_TAC);
