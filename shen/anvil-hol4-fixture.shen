\\ A real ANVIL planner invocation over a closed synthetic theory. The output
\\ is proposal data only. The HOL4 replay gate consumes the records separately.

(define buri.anvil.fixture-kb
 -> [[all x [x = x]]
     [all x [all y [[x = y] => [y = x]]]]
     [all x [all y [all z [[[x = y] & [y = z]] => [x = z]]]]]
     [[a = b] => goal]
     [a = b] [b = c]])

(define buri.anvil.emit-steps
  [] -> (output "ANVIL_HOL4_END~%")
  [[Banner Slice Formula] | Rest] ->
    (do (output "ANVIL_HOL4_STEP|~S|~S|~S~%" Banner Slice Formula)
        (buri.anvil.emit-steps Rest)))

(define buri.anvil.run-fixture
 -> (let KB (buri.anvil.fixture-kb)
          Ctx (anvil.make-kb-context KB goal)
          Res (anvil.plan-cases 0 [a = b] Ctx (anvil.plan.empty))
          RootId (hd Res)
          State (hd (tl Res))
          Expls (reverse (nth 1 State))
          Keep (if (= RootId -1) [] (anvil.reachable-ids [RootId] Expls []))
          Steps (anvil.build-minimal-steps Expls Keep Expls)
       (do (output "ANVIL_HOL4_META root=~S explored=~S kept=~S~%"
                   RootId (nth 3 State) (length Keep))
           (buri.anvil.emit-steps Steps))))

(buri.anvil.run-fixture)
