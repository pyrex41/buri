open Selection5Theory Link6Theory ActiveKeysTheory ReconstructTheory AgendaTheory IssuedTheory AllocationDataTheory AllocationKeysTheory ProducingTheory FlexRowsTheory DialogTheory HeapTheory HolKernel Parse boolLib bossLib WitnessDataTheory DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory; val _=new_theory "ProvenanceN";
open HolKernel Parse boolLib bossLib SpecializeTheory GenerateTheory;
val _ = computeLib.upd_compset intReduce.add_int_compset;
fun decomp t = let val (h,args)=strip_comb t in (fst(dest_const h),args) end;
fun lines f =
 let val inp=TextIO.openIn f
     fun loop acc = case TextIO.inputLine inp of NONE => rev acc | SOME s=>loop(s::acc)
 in loop [] before TextIO.closeIn inp end;
open HolKernel Parse boolLib bossLib listTheory integerTheory SpecializeTheory
 MachineTheory ClockTheory InlineTheory GenerateTheory AtlasReplayTheory BridgeTheory;
fun MP th a=Thm.MP th a handle ex=>(Globals.max_print_depth:=12;print_thm th; print "\n"; print_thm a;raise ex);
val n = “clock:num”;
val outvar = “v:datum”;
val xvar = “x:datum”;
val yvar = “y:datum”;
val prog = “onlineV3”;
val data = fn xs=>listSyntax.mk_list(xs,“:datum”);
val elts = fst o listSyntax.dest_list;
val valof = rand o concl;
fun pathInfo s = case String.tokens Char.isSpace s of
   [label,path,arity] => (label,Parse.typedTerm [QUOTE path] “:bool list”,valOf(Int.fromString arity))
 | _ => raise Fail "malformed path";
val paths = map pathInfo (lines "apaths");
val forks = [prove(“forkD l r f (T::bs) = r f bs”,simp [forkD_def]),prove(“forkD l r f (F::bs) = l f bs”,simp [forkD_def])];
fun lookup def t =
  let val (_,args) = strip_comb t
      val th = foldl (fn (a,th) => AP_THM th a) def args
      fun reduce t = if is_comb t andalso is_abs(rator t) then BETA_CONV t
                     else (FIRST_CONV (map REWR_CONV forks) ORELSEC RATOR_CONV reduce) t
  in CONV_RULE (RAND_CONV (REPEATC reduce)) th end;
fun normal t =
 let val step = PURE_REWRITE_CONV [bind_assoc,bind_ret,HD,TL] THENC DEPTH_CONV BETA_CONV
 in QCONV (REPEATC (CHANGED_CONV step)) t end;
fun under t = mk_abs(n,t);
fun unfoldEq (label,ix,ar) =
 let val xs=List.tabulate(ar,fn i=>mk_var("arg"^Int.toString i,“:datum”))
     val av=data xs
     val c=“run ^prog (SUC ^n) ^ix ^av unused”
     val eq=PURE_REWRITE_CONV [CONJUNCT2 run_def] c
     val th=CONV_RULE (RAND_CONV normal) (TRANS eq (lookup onlineV3_def (rhs(concl eq))))
     val body=rhs(concl th)
 in (label,ix,xs,body,th) end;
open RawTheory MeasureTheory arithmeticTheory;
val rules=map unfoldEq paths;
fun entry name=valOf(List.find(fn (s,_,_,_,_)=>s=name) rules);
fun path label= #2(entry label);
fun eqn label= #5(entry label);
val [sp,mg,cp,ge,ac,ag,ins,mt,wh,em,wt,gr,ga,dec,wi,fo,act,kn,en] =
 map path ["split","msg","couple","generalize","accept","agree","instance","matches","whistle","embed","weight","growing","embeds","decide","widen","fold","actuals","known","enter"];
val sim=[headD_def,tailD_def,pairD_def,numberD_def,bind_ret,equalD_def,truth_def,branch_def,enc_def];

open SourceDTheory OriginDTheory;
open InvertTheory;
val iv=[bind_invert,ret_eq,branch_eq,head_eq,tail_eq,equalD_def,truth_def,pairD_def,bind_ret,enc_def];
val [drv,arg,mat,prj,prim,var0]=map path ["drive","args","material","project","primitive","variable"];
val iv=bool1::iv;
fun inv name = simp (eqn name::iv) >> rpt strip_tac >> gvs [];
val zero = simp [Once run_def,ret_def];
open LexicalTheory GatherITheory SiteITheory alistTheory;
Definition topPairN_def:
 (topPairN (Cell (Sym 167) (Cell (Cell (Sym 8) (Cell (Cell pol (Cell path Nil)) Nil)) rest)) = [(path,pol)]) ∧
 (topPairN x = [])
End
Definition livePairN_def:
 (livePairN mode (Cell a b) =
  case mode of
   NodeD => if a = Sym 8 then [] else topPairN (Cell a b) ++
    livePairN (if a = Sym 39 then SkipKeyD else if a = Sym 38 then SkipViewD else ArgsD) b
  | ArgsD => livePairN NodeD a ++ livePairN ArgsD b
  | SkipKeyD => livePairN ActualsD b
  | ActualsD => livePairN ArgsD a
  | SkipViewD => livePairN ArgsD b) ∧
 (livePairN mode atom = [])
End
Definition sourcePairN_def:
 (sourcePairN mode z (Cell a b) =
  case mode of
   BodyD => if a = Sym 8 then [] else
     if a = Sym 167 then (z,frontI b)::sourcePairN PolicyD z b else
     if a = Sym 15 then sourcePairN (BranchD 0) z b else
     if a = Sym 5 then sourcePairN CallD z b else sourcePairN ChildrenD z b
  | ChildrenD => sourcePairN BodyD (Cell (Num 0) z) a ++ sourcePairN ChildrenD (Cell (Num 1) z) b
  | CallD => sourcePairN ChildrenD z b
  | BranchD i => sourcePairN BodyD (Cell (Num (&i)) z) a ++ sourcePairN (BranchD (SUC i)) z b
  | PolicyD => sourcePairN BinderD z b
  | BinderD => sourcePairN InsideD z b
  | InsideD => sourcePairN BodyD (Cell (Num 0) z) a) ∧
 (sourcePairN mode z atom = [])
End
Definition checkedPairN_def:
 checkedPairN z u v ⇔ EVERY (λpath. MEM path (sourcePairN BodyD z u)) (livePairN NodeD v)
End
Definition subPairN_def:
 subPairN m a b ⇔ ∀p. MEM p (livePairN m a) ⇒ MEM p b
End
val scan=[subPairN_def,livePairN_def,topPairN_def,enc_def,sourcePairN_def];
Theorem materialIPairN:
 ∀n p x y. run onlineV3 n ^mat [p;x] unused = ret y ⇒ livePairN NodeD y = livePairN NodeD x ∨ livePairN NodeD y = []
Proof
 Cases >- zero >> rpt gen_tac >> inv "material" >> simp scan
QED
Theorem variableIPairN:
 ∀n x ns ps y. run onlineV3 n ^var0 [x;ns;ps] unused = ret y ⇒
 livePairN NodeD y = livePairN NodeD x ∨ livePairN NodeD y = []
Proof
 Induct >- zero >> rpt gen_tac >> inv "variable" >> metis_tac [materialIPairN]
QED

val [un,bi,ari]=map path ["unary","binary","arithmetic"];
Theorem unaryIPairN:
 ∀n i a xs v. run onlineV3 n ^un [i;a;xs] unused = ret v ⇒
 v=Cell i xs ∨ livePairN NodeD v=[]
Proof Cases >- zero >> rpt gen_tac >> inv "unary" >> simp scan
QED
Theorem arithmeticIPairN:
 ∀n i a b xs v. run onlineV3 n ^ari [i;a;b;xs] unused = ret v ⇒
 v=Cell i xs ∨ livePairN NodeD v=[]
Proof Cases >- zero >> rpt gen_tac >> inv "arithmetic" >> simp scan
QED
Theorem binaryIPairN:
 ∀n i a b xs v. run onlineV3 n ^bi [i;a;b;xs] unused = ret v ⇒
 v=Cell i xs ∨ livePairN NodeD v=[]
Proof Cases >- zero >> rpt gen_tac >> inv "binary" >> simp scan >> metis_tac [arithmeticIPairN]
QED
Theorem projectIPairN:
 ∀n i a xs v. run onlineV3 n ^prj [i;Cell (Sym 38) a;Cell (Cell (Sym 38) a) xs] unused = ret v ⇒
 v=Cell i (Cell (Cell (Sym 38) a) xs) ∨ subPairN NodeD v (livePairN ArgsD (Cell (Cell (Sym 38) a) xs))
Proof
 Cases >- zero >> rpt gen_tac >> inv "project" >>
 TRY (drule materialIPairN >> strip_tac) >> simp scan >> metis_tac []
QED
Theorem primitiveIPairN:
 ∀n i xs v. run onlineV3 n ^prim [i;xs] unused = ret v ⇒
 v=Cell i xs ∨ subPairN NodeD v (livePairN ArgsD xs)
Proof
 Cases >- zero >> rpt gen_tac >> inv "primitive" >> gvs [bool1,pairD_def,ret_eq] >>
 TRY (drule projectIPairN >> simp [] >> NO_TAC) >>
 TRY (drule unaryIPairN >> strip_tac) >> TRY (drule binaryIPairN >> strip_tac) >> simp [subPairN_def]
QED


Theorem actualsIPairN:
 ∀n xs ps y. run onlineV3 n ^act [xs;ps] unused = ret y ⇒ subPairN ArgsD y (livePairN ArgsD xs)
Proof
 Induct >- zero >> rpt gen_tac >> inv "actuals" >> fs scan >> res_tac >> metis_tac []
QED
Theorem foldIPairN:
 ∀n f xs ps why y. run onlineV3 n ^fo [f;xs;ps;why] unused = ret y ⇒ subPairN NodeD y (livePairN ArgsD xs)
Proof Cases >- zero >> rpt gen_tac >> inv "fold" >> drule actualsIPairN >> simp scan
QED
Theorem widenIPairN:
 ∀n f xs ps old y. run onlineV3 n ^wi [f;xs;ps;old] unused = ret y ⇒ subPairN NodeD y (livePairN ArgsD xs)
Proof Cases >- zero >> rpt gen_tac >> inv "widen" >> drule foldIPairN >> simp []
QED
Theorem decideIPairN:
 ∀n f xs ps h y. run onlineV3 n ^dec [f;xs;ps;h] unused = ret y ⇒ subPairN NodeD y (livePairN ArgsD xs)
Proof Cases >- zero >> rpt gen_tac >> inv "decide" >> metis_tac [widenIPairN,foldIPairN]
QED
Theorem enterIPairN:
 ∀n f xs h y. run onlineV3 n ^en [f;xs;h] unused = ret y ⇒ subPairN NodeD y (livePairN ArgsD xs)
Proof Cases >- zero >> rpt gen_tac >> inv "enter" >> metis_tac [decideIPairN,foldIPairN]
QED

val [ab,ef,cp0,pp,sib,ch,und,br]=map path ["abstraction","effect-proof","call-proof","prim-proof","sibling","chosen","undecided","branch"];
Theorem abstractionIPairN:
 ∀n p i z x v. run onlineV3 n ^ab [p;Sym i;z;x] unused = ret v ⇒
 livePairN NodeD (frontI v) = (z,p)::livePairN NodeD (frontI x)
Proof Cases >- zero >> rpt gen_tac >> inv "abstraction" >> simp (frontI_def::scan)
QED
Theorem effectIPairN:
 ∀n x v. run onlineV3 n ^ef [x] unused = ret v ⇒
 livePairN NodeD (frontI v) = livePairN NodeD (frontI x)
Proof Cases >- zero >> rpt gen_tac >> inv "effect-proof" >> simp (frontI_def::scan)
QED
Theorem callIPairN:
 ∀n f x h v. run onlineV3 n ^cp0 [f;x;h] unused = ret v ⇒
 subPairN NodeD (frontI v) (livePairN ArgsD (frontI x))
Proof Cases >- zero >> rpt gen_tac >> inv "call-proof" >> simp [frontI_def] >> metis_tac [enterIPairN]
QED
Theorem simpleTopIPairN:
 i ≠ 167 ⇒ topPairN (Cell (Sym i) l) = []
Proof simp [topPairN_def]
QED
Theorem primIPairN:
 ∀n i x v. ¬MEM i [8;167;38;39] ⇒ run onlineV3 n ^pp [Sym i;x] unused = ret v ⇒
 subPairN NodeD (frontI v) (livePairN ArgsD (frontI x))
Proof
 Cases >- zero >> rpt gen_tac >> inv "prim-proof" >> drule primitiveIPairN >> strip_tac >>
 gvs [frontI_def] >> simp [subPairN_def,livePairN_def,simpleTopIPairN]
QED
Theorem siblingIPairN:
 ∀n x y v. run onlineV3 n ^sib [x;y] unused = ret v ⇒
 livePairN ArgsD (frontI v) = livePairN NodeD (frontI x) ++ livePairN ArgsD (frontI y)
Proof Cases >- zero >> rpt gen_tac >> inv "sibling" >> simp (frontI_def::scan)
QED
Theorem chosenIPairN:
 ∀n tag g x v. run onlineV3 n ^ch [tag;g;x] unused = ret v ⇒
 livePairN NodeD (frontI v) = livePairN NodeD (frontI x)
Proof Cases >- zero >> rpt gen_tac >> inv "chosen" >> simp [frontI_def]
QED
Theorem undecidedIPairN:
 ∀n g x y v. run onlineV3 n ^und [g;x;y] unused = ret v ⇒
 livePairN NodeD (frontI v) = livePairN NodeD (frontI g) ++ livePairN NodeD (frontI x) ++ livePairN NodeD (frontI y)
Proof Cases >- zero >> rpt gen_tac >> inv "undecided" >> simp (frontI_def::scan)
QED

Theorem branchIPairN:
 ∀n g a b ns ps h z v. run onlineV3 n ^br [g;a;b;ns;ps;h;z] unused = ret v ⇒
 ∀p. MEM p (livePairN NodeD (frontI v)) ⇒
 MEM p (livePairN NodeD (frontI g)) ∨
 (∃m y. run onlineV3 m ^drv [a;ns;ps;h;Cell (Num 1) z] unused = ret y ∧ MEM p (livePairN NodeD (frontI y))) ∨
 (∃m y. run onlineV3 m ^drv [b;ns;ps;h;Cell (Num 2) z] unused = ret y ∧ MEM p (livePairN NodeD (frontI y)))
Proof
 Cases >- zero >> rpt gen_tac >> inv "branch" >>
 TRY (drule chosenIPairN >> strip_tac) >> TRY (drule undecidedIPairN >> strip_tac) >>
 gvs [] >> metis_tac []
QED
(* The exact emitted header and proof node agree on both path and policy. *)
Theorem drivingIPairN:
 ∀args x. legalI args x ⇒
 ∀n ns ps h z v. run onlineV3 n (if args then ^arg else ^drv) [x;ns;ps;h;z] unused = ret v ⇒
 subPairN (if args then ArgsD else NodeD) (frontI v) (sourcePairN (if args then ChildrenD else BodyD) z x)
Proof
ho_match_mp_tac legalI_ind >> simp [subPairN_def] >> rpt conj_tac >> rpt gen_tac >>
 ((Cases_on ‘n’ ORELSE (strip_tac >> rpt gen_tac >> Cases_on ‘n’)) >- zero) >>
 simp (eqn "drive"::eqn "args"::iv) >> rpt strip_tac >> gvs [bool1,frontI_def,sourcePairN_def,frontI_def] >>
 TRY (drule variableIPairN >> simp [livePairN_def] >> metis_tac [MEM] >> NO_TAC) >>
 TRY (fs [livePairN_def] >> NO_TAC) >>
 FIRST [drule abstractionIPairN,drule effectIPairN,drule branchIPairN,drule callIPairN,drule siblingIPairN,
   (drule_at Any primIPairN >> simp [])] >>
 simp [subPairN_def] >> strip_tac >> gvs [] >> metis_tac []
QED
Theorem drive_sourceIPairN:
 legalI F a ∧ run onlineV3 n ^drv [a;ns;ps;h;z] unused = ret v ⇒
 checkedPairN z a (frontI v)
Proof
 strip_tac >> drule drivingIPairN >> simp [subPairN_def,checkedPairN_def,EVERY_MEM] >> metis_tac []
QED
val [sl,ct,wk,psh,fnsh,bd,pr,st,mn]=map path ["select","certify","work","push","finish","bodies","proofs","start","main"];
Definition belongsPairN_def:
 belongsPairN (ds:(num # datum # datum) list) k y ⇔ ∃i ns a. frontI k = Sym i ∧ ALOOKUP ds i = SOME (ns,a) ∧
 checkedPairN (enc [Sym i]) a y
End
Theorem certifyIPairN:
 ∀n k vs u v. run onlineV3 n ^ct [k;vs;u] unused = ret v ⇒
 ∃c. v = item k vs (frontI u) c
Proof Cases >- zero >> rpt gen_tac >> inv "certify" >> simp [item_def,enc_def,frontI_def]
QED
Theorem selectIPairN:
 ∀ds n k h v. wfTableI ds ∧ run onlineV3 n ^sl [tableI ds;k;h] unused = ret v ⇒
 ∃vs y c. v = item k vs y c ∧ belongsPairN ds k y
Proof
Induct >- (Cases >- zero >> inv "select" >> fs [tableI_def,headD_def,fail_def,ret_def]) >>
 gen_tac >> PairCases_on ‘h’ >> Cases >- zero >> rpt gen_tac >>
 simp (eqn "select"::tableI_def::rowD_def::iv) >> rpt strip_tac >> gvs [bool1,frontI_def,wfTableI_def]
 >- (drule certifyIPairN >> strip_tac >> drule_all drive_sourceIPairN >>
     simp [belongsPairN_def,frontI_def,ALOOKUP_def,enc_def] >> metis_tac [])
 >> res_tac >> gvs [belongsPairN_def,frontI_def,ALOOKUP_def] >> metis_tac []
QED

Inductive donePairN:
[~empty:] donePairN ds Nil
[~add:] belongsPairN ds k y ∧ donePairN ds rest ⇒ donePairN ds (Cell (item k vs y c) rest)
End
Theorem workIPairN:
 ∀n.
 (∀ds todo acc v. wfTableI ds ∧ donePairN ds acc ∧
 run onlineV3 n ^wk [tableI ds;todo;acc] unused = ret v ⇒ donePairN ds v) ∧
 (∀ds k h rest acc u v. wfTableI ds ∧ donePairN ds (Cell u acc) ∧
 run onlineV3 n ^psh [tableI ds;k;h;rest;acc;u] unused = ret v ⇒ donePairN ds v)
Proof
 Induct >- simp [run_def,ret_def] >> conj_tac >> rpt gen_tac
 >- (inv "work" >> TRY (drule_all selectIPairN >> strip_tac >> gvs []) >>
     metis_tac [donePairN_add])
 >> inv "push" >> metis_tac []
QED




Definition linkedPairN_def:
 linkedPairN ds r d ⇔ ∃rs. r = bodiesI rs ∧ d = proofsI rs ∧
 EVERY (λ(k,vs,y,c). belongsPairN ds k y) rs
End
Theorem splitIPairN:
 ∀ds acc. donePairN ds acc ⇒ ∀n r d.
 run onlineV3 n ^bd [acc] unused = ret r ∧ run onlineV3 n ^pr [acc] unused = ret d ⇒ linkedPairN ds r d
Proof
 gen_tac >> ho_match_mp_tac donePairN_ind >> rpt conj_tac >> rpt gen_tac >>
 ((Cases_on ‘n’ ORELSE (strip_tac >> Cases_on ‘n’)) >- simp [run_def,ret_def]) >>
 simp (eqn "bodies"::eqn "proofs"::item_def::iv) >> rpt strip_tac >> gvs []
 >- (simp [linkedPairN_def] >> qexists_tac ‘[]’ >> simp [bodiesI_def,proofsI_def,enc_def])
 >> res_tac >> fs [linkedPairN_def] >> qexists_tac ‘(k,vs,y,c)::rs'’ >>
 simp [bodiesI_def,proofsI_def,rowD_def,enc_def]
QED

Theorem finishIPairN:
 ∀n ds acc k r d. donePairN ds acc ∧ run onlineV3 n ^fnsh [k;acc] unused = ret (enc [k;r;d]) ⇒ linkedPairN ds r d
Proof Cases >- zero >> rpt gen_tac >> inv "finish" >> metis_tac [splitIPairN]
QED
Theorem startIPairN:
 ∀n ds k r d. wfTableI ds ∧ run onlineV3 n ^st [tableI ds;k] unused = ret (enc [k;r;d]) ⇒ linkedPairN ds r d
Proof
 Cases >- zero >> rpt gen_tac >> inv "start" >>
 metis_tac [SIMP_RULE (srw_ss()) [enc_def] finishIPairN,CONJUNCT1 (SPEC_ALL workIPairN),donePairN_empty]
QED
Theorem mainIPairN:
 ∀n ds s r d. wfTableI ds ∧ run onlineV3 n ^mn [tableI ds;s] unused = ret (enc [rootKey s;r;d]) ⇒ linkedPairN ds r d
Proof
 Cases >- zero >> rpt gen_tac >> inv "main" >>
 fs [rootKey_def,enc_def] >> metis_tac [SIMP_RULE (srw_ss()) [enc_def] startIPairN]
QED
Theorem successful_onlineIPairN:
 wfTableI ds ∧ specOnline (tableI ds) s r d ⇒ linkedPairN ds r d
Proof
 rw [specOnline_def,acalls_def,yields_def] >>
 first_x_assum (qspec_then ‘b’ mp_tac) >> simp [] >> metis_tac [mainIPairN]
QED
open RowsGTheory AgendaFTheory;
Theorem eraseHeadN:
 ∀x. MAP FST (topPairN x)=top6 x
Proof ho_match_mp_tac topPairN_ind >> simp [topPairN_def,top6_def] >> rpt strip_tac >> rpt (CASE_TAC >> simp [])
QED
Theorem eraseN:
 ∀x m. MAP FST (livePairN m x)=liveD m x
Proof Induct >> simp [livePairN_def,liveD_def] >> Cases >>
 simp [livePairN_def,liveD_def,eraseHeadN] >> rw [] >> simp [eraseHeadN]
QED
Theorem originPolicyN:
 wfTableI ds ∧ specOnline (tableI ds) s r d ∧ zipG r d=SOME recs ∧
 MEM (key,vs,y,c) recs ∧ MEM (path,pol) (livePairN NodeD y) ⇒
 (∃i ns a. frontI key=Sym i ∧ ALOOKUP ds i=SOME (ns,a) ∧
           MEM (path,pol) (sourcePairN BodyD (enc [Sym i]) a)) ∧
 INDEX_OF path (registryI recs)=SOME (idsD (registryI recs) path) ∧
 idsD (registryI recs) path < LENGTH (registryI recs)
Proof
 strip_tac >> drule_all successful_onlineIPairN >> simp [linkedPairN_def,EVERY_MEM] >>
 strip_tac >> gvs [zip_exactG] >>
 ‘liveI recs key path’ by
 (simp [liveI_def] >> qexistsl_tac [‘vs’,‘y’,‘c’] >> simp [] >>
 mp_tac (Q.SPECL [‘y’,‘NodeD’] eraseN) >> disch_then (SUBST1_TAC o SYM) >> simp [MEM_MAP] >> qexists_tac ‘(path,pol)’ >> simp []) >>
 drule registeredI >> simp [] >>
 first_x_assum (qspec_then ‘(key,vs,y,c)’ mp_tac) >>
 simp [belongsPairN_def,checkedPairN_def,EVERY_MEM] >> metis_tac []
QED
val _=export_theory();
