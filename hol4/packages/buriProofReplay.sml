(* A small, bounded proof-plan reader.  Text is data only.  The tactic
   vocabulary below is closed, so an agent cannot cause HOL to evaluate code. *)
structure buriProofReplay = struct
  open HolKernel Parse boolLib bossLib

  val max_bytes = 65536
  val max_goals = 4


  fun fail s = raise Fail ("BURI_REPLAY_" ^ s)
  fun read name =
    let val f = TextIO.openIn name
        val s = TextIO.inputN (f, max_bytes + 1)
        val _ = TextIO.closeIn f
    in if size s > max_bytes then fail "TOO_LARGE" else s end
  fun lines s = String.tokens (fn c => c = #"\n" orelse c = #"\r") s
  fun words s = String.tokens Char.isSpace s


  fun expected () =
    let val xs = lines (read "expected.txt")
        val xs = List.filter (fn x => x <> "") xs
    in if null xs orelse length xs > max_goals orelse List.exists (fn x => List.exists Char.isSpace (String.explode x)) xs
       then fail "BAD_EXPECTED" else xs end

  (* This closed vocabulary produces ordinary kernel theorems.  THEN is a
     sequencing marker, not an evaluator for text supplied by the agent. *)
  fun atom "REFL" = REFL_TAC
    | atom "SIMP" = SIMP_TAC bool_ss []
    | atom "EVAL" = EVAL_TAC
    | atom "DECIDE" = DECIDE_TAC
    | atom "GEN" = GEN_TAC
    | atom "STRIP" = STRIP_TAC
    | atom "CONJ" = CONJ_TAC
    | atom "METIS" = METIS_TAC []
    | atom _ = fail "BAD_TACTIC"
  fun tactic toks =
    if null toks orelse length toks > 64 then fail "BAD_TACTIC"
    else let val ts = map atom (List.filter (fn x => x <> "THEN") toks)
         in case ts of [] => fail "BAD_TACTIC" | t::rest => List.foldl (fn (u,v) => v THEN u) t rest end

  fun parse_plan () =
    let val ls = List.filter (fn x => x <> "") (lines (read "proof.plan"))
        fun one line =
          case String.fields (fn c => c = #"\t") line of
            [id, rest] => (id, words rest)
          | _ => fail "BAD_PLAN"
    in if length ls > max_goals then fail "BAD_PLAN_COUNT" else map one ls end

  fun lookup goals id =
    case List.filter (fn (name,_) => name = id) goals of
      [goal] => goal
    | _ => fail "MISSING_OR_AMBIGUOUS"
  fun safe_name s = String.translate (fn #"." => "_" | c => str c) s

  fun replay goals =
    let val ids = expected ()
        val plan = parse_plan ()
        val plan_ids = map fst plan
        val selected = map (lookup goals) ids
        val _ = if ids = plan_ids andalso length (Lib.mk_set (map safe_name ids)) = length ids
                then () else fail "ID_MISMATCH"
        fun one ((id,tm),(_,toks)) =
          let val th = prove (tm, tactic toks)
              val _ = if null (hyp th) andalso null (free_vars tm)
                          andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
                          andalso aconv (concl th) tm
                      then () else fail "UNSOUND_RESULT"
              val _ = save_thm ("buriProofReplay_" ^ safe_name id, th)
          in () end
        val _ = ListPair.appEq one (selected, plan)
    in () end
end
