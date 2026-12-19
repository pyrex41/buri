open HolKernel Parse boolLib bossLib;
val _ = new_theory "buriReplay";

(* Only fixed atoms from the synthetic task can enter a proof. *)
val antecedent = ``(a:num) = b``;
val consequent = ``goal:bool``;
val rule = mk_imp (antecedent,consequent);
val expected = mk_imp (rule,mk_imp (antecedent,consequent));
fun atom "[a = b]" = antecedent
  | atom "goal" = consequent
  | atom _ = raise Fail "unknown atom";
fun reconstruct line =
  case String.fields (fn c => c = #"|") line of
    ["ANVIL_HOL4_STEP",_,slice,result] =>
      let
        fun readAtom ("["::"a"::"="::"b"::"]"::xs) = (antecedent,xs)
          | readAtom ("goal"::xs) = (consequent,xs)
          | readAtom _ = raise Fail "unknown atom"
        fun brackets #"[" = " [ "
          | brackets #"]" = " ] "
          | brackets c = str c
        val tokens = String.tokens Char.isSpace (String.translate brackets slice)
        val (p,t1) = readAtom (case tokens of "["::"["::xs => xs | _ => raise Fail "slice")
        val (q,t2) = readAtom (case t1 of "=>"::xs => xs | _ => raise Fail "rule")
        val (r,t3) = readAtom (case t2 of "]"::xs => xs | _ => raise Fail "rule end")
        val _ = if t3 = ["]"] then () else raise Fail "slice end"
        val th = MP (ASSUME (mk_imp(p,q))) (ASSUME r)
        val closed = DISCH rule (DISCH antecedent th)
      in
        if aconv (concl th) (atom result) andalso null (hyp closed)
           andalso aconv (concl closed) expected
        then closed else raise Fail "wrong result"
      end
  | _ => raise Fail "unsupported record";

val input = TextIO.openIn "candidate.txt";
val bytes = TextIO.inputN(input,4097);
val _ = TextIO.closeIn input;
val proof =
  case String.fields (fn c => c = #"\n") bytes of
    [line,""] => if size bytes <= 4096 then reconstruct line else raise Fail "oversized"
  | _ => raise Fail "expected one record";
val _ = save_thm ("synthetic_mp",proof);
val _ = export_theory();
