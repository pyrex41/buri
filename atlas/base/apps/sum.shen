(define ledger.show
  [N Total] -> (output "~A entries    adjusted total ~A~%" N Total))
(define ledger.main
  -> (let Args (tl (value *argv*))
        (if (= Args []) (output "Usage: ledger UNITS ...~%")
          (ledger.show (ledger.run (map (fn cli.number) Args))))))
