open HolKernel Parse boolLib bossLib listTheory integerTheory SpecializeTheory;
fun read inp = case TextIO.inputLine inp of SOME s => s | NONE => raise Fail "short file";
fun integer s = valOf (Int.fromString s);
fun parseLine inp = Parse.Term [QUOTE (read inp)];
fun tree join [x] = x
  | tree join [] = raise Fail "empty tree"
  | tree join xs = let val (l,r) = Lib.split_after (length xs div 2) xs
                   in join (tree join l, tree join r) end;
fun both a b = list_mk_comb(a,b);
val sources = ref ([] : (string * thm) list);
fun program inp name =
  let val count = integer (read inp)
      val bodies = List.tabulate(count,fn _ => parseLine inp)
      val tm = tree (fn (a,b) => both “forkD” [a,b]) bodies
      val _ = if null (free_vars tm) then () else raise Fail "open program"
      val def = case List.find (fn (s,_) => s=name) (!sources) of
        SOME (_,d) => if aconv tm (rhs(concl d)) then d else raise Fail "inconsistent embedding"
      | NONE => let val d = new_definition(name^"_def",mk_eq(mk_var(name,type_of tm),tm))
                in sources := (name,d)::(!sources); d end
  in (count,lhs(concl def),def) end;
val forks = [prove(“forkD l r f (T::bs) = r f bs”,simp [forkD_def]),prove(“forkD l r f (F::bs) = l f bs”,simp [forkD_def])];
val branch_rules = [prove(“branch (Sym 1) a b = a”,simp [branch_def]),
                    prove(“branch (Sym 0) a b = b”,simp [branch_def])];
val ff = “ff:oracle” and gg = “gg:oracle”;
fun inst f g = subst [ff |-> f,gg |-> g];
fun lookup def t =
  let val (_,args) = strip_comb t
      val th = foldl (fn (a,th) => AP_THM th a) def args
      fun reduce t = if is_comb t andalso is_abs(rator t) then BETA_CONV t
                     else (FIRST_CONV (map REWR_CONV forks) ORELSEC RATOR_CONV reduce) t
  in CONV_RULE (RAND_CONV (REPEATC reduce)) th end;
val ground = ["equalD","addD","subD","mulD","lessD"];
fun prim t =
  if is_comb t andalso type_of t = “:answer” andalso
     is_const (fst(strip_comb t)) andalso mem (fst(dest_const(fst(strip_comb t)))) ground andalso
     null (free_vars t)
  then (CHANGED_CONV EVAL THENC intLib.REDUCE_CONV THENC TRY_CONV EVAL THENC TRY_CONV (REWR_CONV (SYM (SPEC_ALL ret_def)))) t else NO_CONV t;
val reduce = FIRST_CONV (map REWR_CONV (branch_rules @
  [bind_assoc,bind_ret,HD,TL] @ List.concat(map CONJUNCTS [headD_def,tailD_def,pairD_def,numberD_def])));
val top = BETA_CONV ORELSEC reduce ORELSEC prim;
fun simplify t =
  let val (h,args) = strip_comb t
      val n = if is_const h then fst(dest_const h) else ""
  in if mem n ["Cell","Num","Sym","Nil"] then ALL_CONV t
     else if n="bind" andalso length args=2 then
       (LAND_CONV simplify THENC
         ((reduce THENC simplify) ORELSEC RAND_CONV simplify)) t
     else ((top THENC simplify) ORELSEC
          (SUB_CONV simplify THENC TRY_CONV (top THENC simplify))) t
  end;
exception Rejected of int;
fun audit th =
  if null(hyp th) andalso null(free_vars(concl th)) andalso
     (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th)) then th
  else raise Fail "open theorem or unexpected proof dependencies";
fun check src name file =
 let val inp = TextIO.openIn file
     val (_,p,pdef) = program inp src
     val (count,q,qdef) = program inp (name^"_out")
     val _ = print ("embedded "^name^"\n")
     fun row _ = let val links = map integer (String.tokens Char.isSpace (read inp))
                 in (links,parseLine inp) end
     val rows = List.tabulate(count,row)
     val root = integer(read inp)
     val i = parseLine inp
     val j = parseLine inp
     val s = parseLine inp
     val _ = TextIO.closeIn inp
     val rel = tree mk_conj (map #2 rows)
     val R = list_mk_abs([ff,gg],rel)
     val rd = new_definition(name^"_rel_def",mk_eq(mk_var(name^"_rel",type_of R),R))
     val unfold = RIGHT_LIST_BETA (AP_THM (AP_THM rd ff) gg)
     val small = lhs(concl unfold)
     val ih = Vector.fromList (CONJUNCTS (EQ_MP unfold (ASSUME small)))
     fun prove_row (n,(edges,tm)) =
       let 
       val (vs,eq) = strip_forall (inst (mk_comb(p,ff)) (mk_comb(q,gg)) tm)
           val (l,r) = dest_eq eq
           val th1 = CONV_RULE (RAND_CONV simplify) (lookup qdef l)
           val th2 = CONV_RULE (RAND_CONV simplify) (lookup pdef r)
           val rew = map (fn k => Vector.sub(ih,k)) edges
           val th3 = CONV_RULE (RAND_CONV (PURE_REWRITE_CONV rew)) th1
       in if aconv (rhs(concl th3)) (rhs(concl th2)) then GENL vs (TRANS th3 (SYM th2))
          else raise Rejected n
       end
     val steps = tree (uncurry CONJ) (Lib.mapi (curry prove_row) rows)
     val step = GENL [ff,gg] (DISCH small
        (EQ_MP (SYM (INST [ff |-> mk_comb(p,ff),gg |-> mk_comb(q,gg)] unfold)) steps))
     val conclusion = GENL [ff,gg] (DISCH small (Vector.sub(ih,root)))
     val general = SPECL [p,q,i,j,s,lhs(concl rd)] specialization_sound
     val eq = REWR_CONV accepts_def (fst(dest_imp(concl general)))
     val base = prove(fst(dest_conj(rhs(concl eq))),PURE_REWRITE_TAC [unfold,run_def] >> simp [])
     val acceptance = audit (EQ_MP (SYM eq) (CONJ base (CONJ step conclusion)))
     val th = audit (MP general acceptance)
     val _ = save_thm(name^"_accepted",acceptance)
     val _ = save_thm(name^"_sound",th)
 in print ("CHECKED "^name^" "^Int.toString count^" equations\n"); acceptance end;

fun triple gen comp member =
  audit (MATCH_MP (GEN_ALL three_projections) (CONJ member (CONJ comp gen)));

fun reject name file =
  (check "atlasLang" name file; raise Fail ("accepted mutation "^name))
  handle Rejected n => print ("REJECT "^name^" row "^Int.toString n^"\n");
