open HolKernel Parse boolLib bossLib;
val _ = new_theory "buriCost";

(* This task and signature are fixed independently of the hint file.
   The planner's equality laws must be justified by kernel inference. *)
val reverseTask = OS.FileSys.access ("reverse.task",[]);
val names = if reverseTask then ["middle","last","first"] else ["a","b","c"];
val vars = map (fn name => mk_var(name,``:num``)) names;
val pred = mk_var(if reverseTask then "holds" else "p",``:num -> bool``);
val target = if reverseTask then
  ``!middle last first (holds:num -> bool).
      middle = last ==> middle = first ==> (first = last ==> holds last) ==> holds last``
  else ``!a b c (p:num -> bool). a = b ==> b = c ==> (a = c ==> p c) ==> p c``;
val facts = fst (strip_imp (snd (strip_forall target)));
fun symbol name =
  case List.find (fn v => fst(dest_var v) = name) vars of
    SOME v => v
  | NONE => raise Fail "COST_BAD_SYMBOL";
fun require known claim =
  case List.find (fn th => aconv (concl th) claim) known of
      SOME th => th
    | NONE => raise Fail "COST_MISSING_PREMISE";

fun step (line,known) =
  case String.fields (fn x => x = #" ") line of
    ["SYM",i,j] => SYM (require known (mk_eq(symbol i,symbol j))) :: known
  | ["TRANS",i,j,k] =>
      TRANS (require known (mk_eq(symbol i,symbol j)))
            (require known (mk_eq(symbol j,symbol k))) :: known
  | ["MP",i,j,p,k] =>
      if p <> fst(dest_var pred) then raise Fail "COST_BAD_PREDICATE"
      else let val eq = mk_eq(symbol i,symbol j)
           in MP (require known (mk_imp(eq,mk_comb(pred,symbol k))))
                 (require known eq) :: known end
  | [_,_,_,_,_] => raise Fail "COST_BAD_RULE"
  | _ => raise Fail "COST_BAD_RECORD";

val input = BinIO.openIn "candidate.plan";
val data = Byte.bytesToString (BinIO.inputN(input,4097));
val _ = BinIO.closeIn input;
val _ = if size data > 4096 then raise Fail "COST_TOO_LARGE" else ();
val lines = String.fields (fn ch => ch = #"\n") data;
val _ = if List.last lines = "" andalso length lines >= 2 andalso length lines <= 65
        then () else raise Fail "COST_BAD_RECORD";
val result = hd (List.foldl step (map ASSUME facts) (List.take(lines,length lines - 1)));
val closed = GENL (vars @ [pred]) (List.foldr (fn (f,t) => DISCH f t) result facts);
val _ = if null (hyp closed) andalso aconv (concl closed) target then ()
        else raise Fail "COST_WRONG_TARGET";
val _ = save_thm (if reverseTask then "reverse_cost" else "synthetic_cost",closed);
val _ = export_theory();
