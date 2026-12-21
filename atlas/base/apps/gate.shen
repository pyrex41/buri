\\ One pair per line. Allow spaces, tabs, CRLF and blank lines.
(define gate.row
  [Ms Code] Rows -> [[Code Ms] | Rows] where (and (<= 100 Code) (<= Code 599))
  [] Rows -> Rows
  _ _ -> (simple-error "expected one HTTP status (100..599) and duration in ms per line"))

(define gate.finish
  -1 Fields -> Fields
  N Fields -> [N | Fields])

(define gate.read
  In N Fields Rows ->
    (let B (read-byte In)
      (cases (= B -1) (reverse (gate.row (gate.finish N Fields) Rows))
             (= B 10) (gate.read In -1 [] (gate.row (gate.finish N Fields) Rows))
             (element? B [9 13 32]) (gate.read In -1 (gate.finish N Fields) Rows)
             true (gate.read In (cli.digit B (if (= N -1) 0 N)) Fields Rows))))

(define gate.show
  [Verdict Total Errors Slow Peak] ->
    (do (output "~A    requests ~A    5xx ~A    slow ~A    peak ~A ms~%" Verdict Total Errors Slow Peak)
        (if (= Verdict pass) done (shen-jit.exit 1))))

(define gate.go
  [Path] -> (let In (open Path in) Rows (gate.read In -1 [] []) _ (close In)
              (gate.show (gate.run Rows)))
  _ -> (do (output "Usage: gate FILE  (rows: HTTP_STATUS MILLISECONDS)~%") (shen-jit.exit 2)))

(define gate.main
  -> (trap-error (gate.go (tl (value *argv*)))
        (/. E (do (output "Input error: ~A~%" (error-to-string E)) (shen-jit.exit 2)))))
