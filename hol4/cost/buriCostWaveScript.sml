open HolKernel Parse boolLib bossLib;
val _ = new_theory "buriCostWave";

(* These targets are fixed independently of search. No rules from the
   planner's knowledge base are added to the hypotheses. *)
val targets = [
 ``!a b:num. a = b ==> b = a``,
 ``!a b c:num. a = b /\ c = b ==> a = c``,
 ``!a b c:num. b = a /\ b = c ==> a = c``,
 ``!a b c:num. a = b /\ b = c ==> c = a``,
 ``!(f:num -> num). !a b:num. a = b ==> f a = f b``,
 ``!(f:num -> num). !a b c:num. a = b /\ b = c ==> f a = f c``,
 ``!a b c d:num. a = b /\ b = c /\ c = d ==> a = d``,
 ``!a b c d:num. a = b /\ c = b /\ d = c ==> a = d``,
 ``!(p:num -> bool). !a b:num. a = b ==> p a ==> p b``,
 ``!(p:num -> bool). !a b c:num. a = b /\ b = c ==> p a ==> p c``];

fun require known claim =
 case List.find (fn th => aconv (concl th) claim) known of
   SOME th => th | NONE => raise Fail "WAVE_MISSING_PREMISE";
fun replay (i,target) =
 let
   val (vars,body) = strip_forall target
   val (premises,_) = strip_imp body
   fun symbol name =
     case List.find (fn v => fst (dest_var v) = name) vars of
       SOME v => v | NONE => raise Fail "WAVE_BAD_SYMBOL"
   fun step (line,known) =
     let fun eq x y = require known (mk_eq(symbol x,symbol y))
         val th = case String.tokens Char.isSpace line of
           ["SYM",x,y] => SYM (eq x y)
         | ["TRANS",x,y,z] => TRANS (eq x y) (eq y z)
         | ["CONG",x,y] => AP_TERM (symbol "f") (eq x y)
         | ["TRANSPORT",x,y] =>
             EQ_MP (AP_TERM (symbol "p") (eq x y))
               (require known (mk_comb(symbol "p",symbol x)))
         | _ => raise Fail "WAVE_BAD_RULE"
     in th::known end
   val input = BinIO.openIn ("case" ^ Int.toString i ^ ".plan")
   val data = Byte.bytesToString (BinIO.inputN(input,4097))
   val _ = BinIO.closeIn input
   val lines = String.tokens (fn c => c = #"\n") data
   val _ = if size data > 4096 orelse null lines orelse length lines > 32
           then raise Fail "WAVE_BAD_SIZE" else ()
   val facts = List.concat (map (CONJUNCTS o ASSUME) premises)
   val result = hd (List.foldl step facts lines)
   val closed = GENL vars (List.foldr (fn (p,t) => DISCH p t) result premises)
   val _ = if null (hyp closed) andalso aconv (concl closed) target andalso
              null (free_vars target) andalso Tag.isEmpty (Thm.tag closed)
           then () else raise Fail "WAVE_WRONG_TARGET"
 in save_thm ("trial_" ^ Int.toString i,closed) end;
val _ = List.app (fn (i,t) => ignore (replay (i,t)))
 (ListPair.zip (List.tabulate (length targets,fn i => i+1),targets));
val _ = export_theory ();
