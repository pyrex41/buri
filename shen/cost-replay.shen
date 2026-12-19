\\ Translate the supported Tarver-plan slices to inert reconstruction hints.
\\ HOL4 independently selects hypotheses by their formulas and checks the goal.
(define buri.cost.transitivity
 -> [all x [all y [all z [[[x = y] & [y = z]] => [x = z]]]]])

(define buri.cost.symmetry
 -> [all x [all y [[x = y] => [y = x]]]])

(define buri.cost.translate
  [[all x [x = x]] [S zero] [all n [[S n] => [P n]]]] [P zero] ->
    (output "BURI_COST BASE ~A ~A 1 2 zero~%" S P)
  [[all n [[S n] => [P n]]] [all n [[P n] => [S [succ n]]]]]
    [all n [[P n] => [P [succ n]]]] ->
    (output "BURI_COST STEP ~A ~A 3 n 2 succ-n~%" S P)
  [Rule [X = Y]] [Y = X] ->
    (output "BURI_COST SYM ~A ~A~%" X Y)
      where (= Rule (buri.cost.symmetry))
  [Rule [Y = Z] [X = Y]] [X = Z] ->
    (output "BURI_COST TRANS ~A ~A ~A~%" X Y Z)
      where (= Rule (buri.cost.transitivity))
  [[[X = Y] => [P Z]] [X = Y]] [P Z] ->
    (output "BURI_COST MP ~A ~A ~A ~A~%" X Y P Z)
  _ _ -> (simple-error "unsupported CoST slice"))

(define buri.cost.emit
  [] -> true
  [[Banner Slice Formula] | Rest] ->
    (do (output "BURI_SLICE ~S ~S ~S~%" Banner Slice Formula)
        (buri.cost.translate Slice Formula)
        (buri.cost.emit Rest)))

(define buri.cost.certify
  KB Goal Steps ->
   (do (plan.begin "Buri synthetic plan" false 12 KB)
       (plan.execute-tarver-plan KB Goal Steps)
       (plan.save-transcript "proof.txt")
       Steps))

(define buri.cost.discover
  KB Goal Hyp ->
    (let Ctx (anvil.make-kb-context KB Goal)
         Res (anvil.plan-cases 0 Hyp Ctx (anvil.plan.empty))
         Root (hd Res)
         State (hd (tl Res))
      (if (= Root -1)
          (simple-error "no ANVIL plan")
          (let Expls (reverse (nth 1 State))
               Keep (anvil.reachable-ids [Root] Expls [])
               Steps (anvil.build-minimal-steps Expls Keep Expls)
            (buri.cost.certify KB Goal Steps)))))
