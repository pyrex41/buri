open HolKernel Parse boolLib bossLib;
val _ = new_theory "buriCost";

(* This task and signature are fixed independently of the hint file.
   The planner's equality laws must be justified by kernel inference. *)
val [a,b,c] = [``a:num``,``b:num``,``c:num``];
val pred = ``p:num -> bool``;
val facts = [mk_eq(a,b),mk_eq(b,c),mk_imp(mk_eq(a,c),mk_comb(pred,c))];
val target = ``!a b c (p:num -> bool). a = b ==> b = c ==> (a = c ==> p c) ==> p c``;
fun symbol "a" = a | symbol "b" = b | symbol "c" = c
  | symbol _ = raise Fail "COST_BAD_SYMBOL";
fun require known claim =
  case List.find (fn th => aconv (concl th) claim) known of
      SOME th => th
    | NONE => raise Fail "COST_MISSING_PREMISE";

fun step (line,known) =
  case String.fields (fn x => x = #" ") line of
    [rule,i,j,k] =>
      let
        val (x,y,z) = (symbol i,symbol j,symbol k)
        val fetch = require known
        val th =
          case rule of
            "TRANS" => TRANS (fetch (mk_eq(x,y))) (fetch (mk_eq(y,z)))
          | "MP" => MP (fetch (mk_imp(mk_eq(x,y),mk_comb(pred,z)))) (fetch (mk_eq(x,y)))
          | _ => raise Fail "COST_BAD_RULE"
      in th::known end
  | _ => raise Fail "COST_BAD_RECORD";

val input = BinIO.openIn "candidate.plan";
val data = Byte.bytesToString (BinIO.inputN(input,4097));
val _ = BinIO.closeIn input;
val _ = if size data > 4096 then raise Fail "COST_TOO_LARGE" else ();
val lines = String.fields (fn ch => ch = #"\n") data;
val _ = if List.last lines = "" andalso length lines >= 2 andalso length lines <= 65
        then () else raise Fail "COST_BAD_RECORD";
val result = hd (List.foldl step (map ASSUME facts) (List.take(lines,length lines - 1)));
val closed = GENL [a,b,c,pred] (List.foldr (fn (f,t) => DISCH f t) result facts);
val _ = if null (hyp closed) andalso aconv (concl closed) target then ()
        else raise Fail "COST_WRONG_TARGET";
val _ = save_thm ("synthetic_cost",closed);
val _ = export_theory();
