open HolKernel Parse boolLib bossLib SpecializeTheory GenerateTheory;
val _ = computeLib.upd_compset intReduce.add_int_compset;
fun decomp t = let val (h,args)=strip_comb t in (fst(dest_const h),args) end;
fun lines f =
 let val inp=TextIO.openIn f
     fun loop acc = case TextIO.inputLine inp of NONE => rev acc | SOME s=>loop(s::acc)
 in loop [] before TextIO.closeIn inp end;
fun memo cmp make =
 let val d=ref(Redblackmap.mkDict cmp)
 in fn a=>case Redblackmap.peek(!d,a) of SOME b=>b | NONE=>
     let val b=make a in d:=Redblackmap.insert(!d,a,b);b end end;
fun atomneq (l,r) = EQT_ELIM(EVAL “^l ≠ ^r”);
val neqAtom=memo (pair_compare (Term.compare,Term.compare)) atomneq;
fun cell t = is_comb t andalso is_comb(rator t) andalso same_const(rator(rator t)) “Cell”;
fun parts t=(rand(rator t),rand t);
val neqL=CONJUNCT1 neq_y and neqR=CONJUNCT2 neq_y;
fun neq l r =
 if cell l andalso cell r then
   let val (a,b)=parts l and (c,d)=parts r
       val (rule,pr)=if aconv a c then (neqR,neq b d) else (neqL,neq a c)
   in MP (INST [“a:datum” |-> a,“b:datum” |-> b,“c:datum” |-> c,“d:datum” |-> d] rule) pr end
 else if cell l orelse cell r then
   let val (a,b)=parts(if cell l then l else r)
       val k=if cell l then r else l
       val v=“Cell a b”
       val goal=if cell l then “^v ≠ ^k” else “^k ≠ ^v”
   in INST [“a:datum” |-> a,“b:datum” |-> b] (EQT_ELIM(EVAL goal)) end
 else neqAtom(l,r);
fun cellPair(a,b)=list_mk_comb(“Cell”,[a,b]);
fun raw label=
 let val rows=map (fn s=>Parse.typedTerm [QUOTE s] “:datum”) (lines(label^".raw"))
 in cellPair(hd rows,cellPair(foldr cellPair “Nil” (tl rows),“Nil”)) end;
