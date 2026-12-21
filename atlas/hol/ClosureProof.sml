val csrc = coreFile "closureSource" "closure.coreast";
val cout = decodeFile "closures" "closure.ast";
val formula = “observeK (evalK closureSource n []
              (Named 0 (More (Lit (Num 7)) (More (Lit x) (Lit Nil)))) initial) =
              observeK (evalK closures_KL n []
              (Named 2 (More (Lit x) (Lit Nil))) initial)”;
val execute = PURE_REWRITE_CONV [csrc,cout] THENC EVAL;
fun equality tm =
  let val (a,b) = dest_eq tm
  in TRANS (execute a) (SYM (execute b)) end;
val total = funpow 20 (fn n => mk_comb(“SUC”,n)) “n:num”;
val full = subst [“n:num” |-> total] formula;
val _ = save_thm("closure_result",closed(GEN_ALL (equality (mk_eq(lhs full,“([x:datum],OK (Cell x (Cell (Num 10) Nil)))”)))));
val _ = save_thm("closure_specialized",closed(GEN_ALL (equality full)));
(* Prove all shorter runs separately. Above the syntax depth, leave an
   arbitrary symbolic remainder of fuel in the normalization proof. *)
fun succs i n = funpow i (fn t => mk_comb(“SUC”,t)) n;
fun atFuel i k = subst [“n:num” |-> succs i k] formula;
fun allDepths i =
  if i=20 then GEN “n:num” (equality full) else
  let val zero = equality (atFuel i “0:num”)
      val step = allDepths (i+1)
      val body = atFuel i “n:num”
  in prove(mk_forall(“n:num”,body),Cases >> metis_tac [zero,step]) end;
val _ = save_thm("closure_all_depths",closed (GEN_ALL (allDepths 0)));
val idout = decodeFile "identity" "identity.ast";
val freshResult = “observeK (evalK identity_KL 32 []
  (Prim EqK (More (Named 1 (More (Lit x) (Lit Nil)))
            (More (Named 1 (More (Lit x) (Lit Nil))) (Lit Nil)))) initial) =
  ([],OK (Sym 0))”;
val _ = save_thm("specialized_fresh",closed(GEN_ALL
  (EQT_ELIM ((PURE_REWRITE_CONV [idout] THENC EVAL) freshResult))));
val tests = TextIO.openIn "cases";
fun runTests n =
  case TextIO.inputLine tests of
    NONE => (TextIO.closeIn tests; print ("CONTRACTS "^Int.toString n^"\n"))
  | SOME s =>
      let val goal = Parse.Term [QUOTE s]
          val t = EVAL goal
          val _ = if aconv (rhs(concl t)) T then () else
                   (print_thm t; raise Fail ("contract "^Int.toString n))
          val _ = save_thm ("case_"^Int.toString n,closed (EQT_ELIM t))
      in runTests (n+1) end;
val _ = runTests 0;
val _ = (decodeFile "forged" "forged.ast"; raise Fail "accepted changed effect")
  handle DecodeMismatch => print "REJECT forged decoder effect\n";
