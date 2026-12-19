open HolKernel Parse boolLib bossLib;
val _ = new_theory "buriCostNat";
val target = ``!(seed:num -> bool) (p:num -> bool).
  seed 0 ==> (!n. seed n ==> p n) ==> (!n. p n ==> seed (SUC n)) ==> !n. p n``;
val (vars,body) = strip_forall target;
val [seed,p] = vars;
val facts = fst (strip_imp body);
fun premise "1" = ASSUME (List.nth(facts,0))
  | premise "2" = ASSUME (List.nth(facts,1))
  | premise "3" = ASSUME (List.nth(facts,2))
  | premise _ = raise Fail "COST_BAD_DEPENDENCY";
val n = ``n:num``;
val ih = mk_comb(p,n);

(* Neither an induction axiom nor a term parser is supplied by the planner. *)
val input = BinIO.openIn "candidate.plan";
val data = Byte.bytesToString (BinIO.inputN(input,4097));
val _ = BinIO.closeIn input;
val _ = if size data > 4096 then raise Fail "COST_TOO_LARGE" else ();
fun instance "zero" = ``0:num``
  | instance "n" = n
  | instance "succ-n" = ``SUC n``
  | instance _ = raise Fail "COST_BAD_INSTANCE";
fun specialize id arg proof =
  (MP (SPEC (instance arg) (premise id)) proof
   handle HOL_ERR _ => raise Fail "COST_BAD_APPLICATION");
fun checked expected th =
  if aconv (concl th) expected then th else raise Fail "COST_BAD_CONCLUSION";
val principle = SPEC p numTheory.INDUCTION;
val (baseGoal,stepGoal) = dest_conj (fst (dest_imp (concl principle)));
val fields = String.fields (fn c => c = #" ");
val branches = case map fields (String.fields (fn c => c = #"\n") data) of
    [["BASE","seed","p",init,rule,arg],
     ["STEP","seed","p",first,x,second,y],[""]] =>
      let val base = specialize rule arg (premise init)
          val next = specialize first x (ASSUME ih)
          val step = GEN n (DISCH ih (specialize second y next))
      in CONJ (checked baseGoal base) (checked stepGoal step) end
  | _ => raise Fail "COST_BAD_BRANCHES";
val result = MP principle branches;
val closed = GENL vars (List.foldr (fn (f,t) => DISCH f t) result facts);
val _ = if null (hyp closed) andalso aconv (concl closed) target then ()
        else raise Fail "COST_WRONG_TARGET";
val _ = save_thm ("synthetic_cost_nat",closed);
val _ = export_theory();
