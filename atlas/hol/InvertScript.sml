open Selection5Theory Link6Theory ActiveKeysTheory ReconstructTheory AgendaTheory IssuedTheory AllocationDataTheory AllocationKeysTheory ProducingTheory FlexRowsTheory DialogTheory HeapTheory HolKernel Parse boolLib bossLib WitnessDataTheory DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory; val _=new_theory "Invert";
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
Theorem bind_invert:
 bind a f = ret v ⇔ ∃x. a = ret x ∧ f x = ret v
Proof
 Cases_on ‘a’ >> Cases_on ‘r’ >> simp [ret_def,bind_def] >>
 Cases_on ‘f d’ >> simp [] >> metis_tac []
QED
Theorem ret_eq:
 ret x = ret y ⇔ x=y
Proof simp [ret_def]
QED
Theorem branch_eq:
 branch c a b = ret v ⇔ (c=Sym 1 ∧ a=ret v) ∨ (c=Sym 0 ∧ b=ret v)
Proof rw [branch_def,fail_def,ret_def] >> simp []
QED
Theorem head_eq:
 headD x = ret v ⇔ ∃t. x=Cell v t
Proof Cases_on ‘x’ >> simp [headD_def,ret_def,fail_def]
QED
Theorem tail_eq:
 tailD x = ret v ⇔ ∃t. x=Cell t v
Proof Cases_on ‘x’ >> simp [tailD_def,ret_def,fail_def]
QED
val iv=[bind_invert,ret_eq,branch_eq,head_eq,tail_eq,equalD_def,truth_def,pairD_def,bind_ret,enc_def];
val [drv,arg,mat,prj,prim,var0]=map path ["drive","args","material","project","primitive","variable"];

Theorem bool1:
 ((if b then (1:num) else 0) = 1 ⇔ b) ∧ ((if b then (1:num) else 0) = 0 ⇔ ¬b)
Proof Cases_on ‘b’ >> simp []
QED
Theorem pair_eq:
 pairD x = ret v ⇔ (∃a b. x=Cell a b ∧ v=Sym 1) ∨ (¬(∃a b. x=Cell a b) ∧ v=Sym 0)
Proof Cases_on ‘x’ >> simp [pairD_def,ret_eq]
QED
val iv=bool1::iv;
fun inv name = simp (eqn name::iv) >> rpt strip_tac >> gvs [];
val zero = simp [Once run_def,ret_def];
Definition subD_def:
 subD m a b ⇔ ∀p. MEM p (liveD m a) ⇒ MEM p b
End
val scan=[subD_def,liveD_def,top6_def,enc_def,sourceD_def];
Theorem materialI:
 ∀n p x y. run onlineV3 n ^mat [p;x] unused = ret y ⇒ liveD NodeD y = liveD NodeD x ∨ liveD NodeD y = []
Proof
 Cases >- zero >> rpt gen_tac >> inv "material" >> simp scan
QED
Theorem variableI:
 ∀n x ns ps y. run onlineV3 n ^var0 [x;ns;ps] unused = ret y ⇒
 liveD NodeD y = liveD NodeD x ∨ liveD NodeD y = []
Proof
 Induct >- zero >> rpt gen_tac >> inv "variable" >> metis_tac [materialI]
QED

val [un,bi,ari]=map path ["unary","binary","arithmetic"];
Theorem unaryI:
 ∀n i a xs v. run onlineV3 n ^un [i;a;xs] unused = ret v ⇒
 v=Cell i xs ∨ liveD NodeD v=[]
Proof Cases >- zero >> rpt gen_tac >> inv "unary" >> simp scan
QED
Theorem arithmeticI:
 ∀n i a b xs v. run onlineV3 n ^ari [i;a;b;xs] unused = ret v ⇒
 v=Cell i xs ∨ liveD NodeD v=[]
Proof Cases >- zero >> rpt gen_tac >> inv "arithmetic" >> simp scan
QED
Theorem binaryI:
 ∀n i a b xs v. run onlineV3 n ^bi [i;a;b;xs] unused = ret v ⇒
 v=Cell i xs ∨ liveD NodeD v=[]
Proof Cases >- zero >> rpt gen_tac >> inv "binary" >> simp scan >> metis_tac [arithmeticI]
QED
Theorem projectI:
 ∀n i a xs v. run onlineV3 n ^prj [i;Cell (Sym 38) a;Cell (Cell (Sym 38) a) xs] unused = ret v ⇒
 v=Cell i (Cell (Cell (Sym 38) a) xs) ∨ subD NodeD v (liveD ArgsD (Cell (Cell (Sym 38) a) xs))
Proof
 Cases >- zero >> rpt gen_tac >> inv "project" >>
 TRY (drule materialI >> strip_tac) >> simp scan >> metis_tac []
QED
Theorem primitiveI:
 ∀n i xs v. run onlineV3 n ^prim [i;xs] unused = ret v ⇒
 v=Cell i xs ∨ subD NodeD v (liveD ArgsD xs)
Proof
 Cases >- zero >> rpt gen_tac >> inv "primitive" >> gvs [bool1,pairD_def,ret_eq] >>
 TRY (drule projectI >> simp [] >> NO_TAC) >>
 TRY (drule unaryI >> strip_tac) >> TRY (drule binaryI >> strip_tac) >> simp [subD_def]
QED


Theorem actualsI:
 ∀n xs ps y. run onlineV3 n ^act [xs;ps] unused = ret y ⇒ subD ArgsD y (liveD ArgsD xs)
Proof
 Induct >- zero >> rpt gen_tac >> inv "actuals" >> fs scan >> res_tac >> metis_tac []
QED
Theorem foldI:
 ∀n f xs ps why y. run onlineV3 n ^fo [f;xs;ps;why] unused = ret y ⇒ subD NodeD y (liveD ArgsD xs)
Proof Cases >- zero >> rpt gen_tac >> inv "fold" >> drule actualsI >> simp scan
QED
Theorem widenI:
 ∀n f xs ps old y. run onlineV3 n ^wi [f;xs;ps;old] unused = ret y ⇒ subD NodeD y (liveD ArgsD xs)
Proof Cases >- zero >> rpt gen_tac >> inv "widen" >> drule foldI >> simp []
QED
Theorem decideI:
 ∀n f xs ps h y. run onlineV3 n ^dec [f;xs;ps;h] unused = ret y ⇒ subD NodeD y (liveD ArgsD xs)
Proof Cases >- zero >> rpt gen_tac >> inv "decide" >> metis_tac [widenI,foldI]
QED
Theorem enterI:
 ∀n f xs h y. run onlineV3 n ^en [f;xs;h] unused = ret y ⇒ subD NodeD y (liveD ArgsD xs)
Proof Cases >- zero >> rpt gen_tac >> inv "enter" >> metis_tac [decideI,foldI]
QED

Definition frontI_def:
 (frontI (Cell a b) = a) ∧ (frontI x=Nil)
End
val [ab,ef,cp0,pp,sib,ch,und,br]=map path ["abstraction","effect-proof","call-proof","prim-proof","sibling","chosen","undecided","branch"];
Theorem abstractionI:
 ∀n p i z x v. run onlineV3 n ^ab [p;Sym i;z;x] unused = ret v ⇒
 liveD NodeD (frontI v) = z::liveD NodeD (frontI x)
Proof Cases >- zero >> rpt gen_tac >> inv "abstraction" >> simp (frontI_def::scan)
QED
Theorem effectI:
 ∀n x v. run onlineV3 n ^ef [x] unused = ret v ⇒
 liveD NodeD (frontI v) = liveD NodeD (frontI x)
Proof Cases >- zero >> rpt gen_tac >> inv "effect-proof" >> simp (frontI_def::scan)
QED
Theorem callI:
 ∀n f x h v. run onlineV3 n ^cp0 [f;x;h] unused = ret v ⇒
 subD NodeD (frontI v) (liveD ArgsD (frontI x))
Proof Cases >- zero >> rpt gen_tac >> inv "call-proof" >> simp [frontI_def] >> metis_tac [enterI]
QED
Theorem simpleTopI:
 i ≠ 167 ⇒ top6 (Cell (Sym i) l) = []
Proof simp [top6_def]
QED
Theorem primI:
 ∀n i x v. ¬MEM i [8;167;38;39] ⇒ run onlineV3 n ^pp [Sym i;x] unused = ret v ⇒
 subD NodeD (frontI v) (liveD ArgsD (frontI x))
Proof
 Cases >- zero >> rpt gen_tac >> inv "prim-proof" >> drule primitiveI >> strip_tac >>
 gvs [frontI_def] >> simp [subD_def,liveD_def,simpleTopI]
QED
Theorem siblingI:
 ∀n x y v. run onlineV3 n ^sib [x;y] unused = ret v ⇒
 liveD ArgsD (frontI v) = liveD NodeD (frontI x) ++ liveD ArgsD (frontI y)
Proof Cases >- zero >> rpt gen_tac >> inv "sibling" >> simp (frontI_def::scan)
QED
Theorem chosenI:
 ∀n tag g x v. run onlineV3 n ^ch [tag;g;x] unused = ret v ⇒
 liveD NodeD (frontI v) = liveD NodeD (frontI x)
Proof Cases >- zero >> rpt gen_tac >> inv "chosen" >> simp [frontI_def]
QED
Theorem undecidedI:
 ∀n g x y v. run onlineV3 n ^und [g;x;y] unused = ret v ⇒
 liveD NodeD (frontI v) = liveD NodeD (frontI g) ++ liveD NodeD (frontI x) ++ liveD NodeD (frontI y)
Proof Cases >- zero >> rpt gen_tac >> inv "undecided" >> simp (frontI_def::scan)
QED

Theorem branchI:
 ∀n g a b ns ps h z v. run onlineV3 n ^br [g;a;b;ns;ps;h;z] unused = ret v ⇒
 ∀p. MEM p (liveD NodeD (frontI v)) ⇒
 MEM p (liveD NodeD (frontI g)) ∨
 (∃m y. run onlineV3 m ^drv [a;ns;ps;h;Cell (Num 1) z] unused = ret y ∧ MEM p (liveD NodeD (frontI y))) ∨
 (∃m y. run onlineV3 m ^drv [b;ns;ps;h;Cell (Num 2) z] unused = ret y ∧ MEM p (liveD NodeD (frontI y)))
Proof
 Cases >- zero >> rpt gen_tac >> inv "branch" >>
 TRY (drule chosenI >> strip_tac) >> TRY (drule undecidedI >> strip_tac) >>
 gvs [] >> metis_tac []
QED
(* The exact emitted header and proof node agree on both path and policy. *)
Theorem headerI:
 ∀n p i z child proof v.
 run onlineV3 n ^ab [p;Sym i;z;Cell child proof] unused = ret v ⇒
 v = Cell (enc [Sym 167;enc [Sym 8;enc [p;z]];Sym i;child])
          (enc [Sym 175;z;p;proof])
Proof Cases >- zero >> rpt gen_tac >> inv "abstraction"
QED
val _=export_theory();
