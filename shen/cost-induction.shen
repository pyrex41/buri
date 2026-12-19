\\ Plan the two subgoals in Shen. Only HOL4 combines them by induction.
(define buri.cost.nat-plan
  Seed Pred ->
    (let Init [Seed zero]
         Promote [all n [[Seed n] => [Pred n]]]
         Advance [all n [[Pred n] => [Seed [succ n]]]]
         Base [Pred zero]
         Step [all n [[Pred n] => [Pred [succ n]]]]
         Refl [all x [x = x]]
      (buri.cost.certify [Refl Init Promote Advance] Step
        [["Base" [Refl Init Promote] Base]
         ["Step" [Promote Advance] Step]])))

(set buri.*steps* (buri.cost.nat-plan seed p))
