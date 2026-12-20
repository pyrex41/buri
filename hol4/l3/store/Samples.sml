(* Project the exact instruction bytes named by each reviewed proposition. *)
val _ = List.app (fn (name,_) =>
  let val bytes = List.nth(storeArgs name,2)
  in checkContinuation 178
      “λsub m ex. EVERY (λ(i,b). m (entry_pc021 sub + i) = SOME b /\
                                   ex (entry_pc021 sub + i)) ^bytes”
  end) goals;
