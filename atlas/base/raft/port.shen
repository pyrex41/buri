\\ The local port speaks one compact array of nonnegative integers per line.
(define port.array
  In Rev N -> (let B (read-byte In)
               (cases (= B 91) (port.array In [(port.array In [] -1) | Rev] -1)
                      (= B 93) (reverse (if (= N -1) Rev [N | Rev]))
                      (= B 44) (port.array In (if (= N -1) Rev [N | Rev]) -1)
                      (and (<= 48 B) (<= B 57)) (port.array In Rev (+ (if (= N -1) 0 (* N 10)) (- B 48)))
                      true (simple-error "invalid port byte"))))
(define port.record
  Request -> (do (set port.*out* [Request | (value port.*out*)]) 0))
(define port.step
  [1 S M] -> (raft.one [S M])
  [2 S M] -> (raft.two [S M])
  [3 S M] -> (raft.three [S M]))
(define port.loop
  In -> (let B (read-byte In)
          (cases (= B -1) done
                 (= B 10) (port.loop In)
                 (= B 91) (let X (port.array In [] -1)
                               _ (set port.*out* [])
                               S (port.step X)
                               _ (output "~S~%" [S (reverse (value port.*out*))])
                             (port.loop In))
                 true (simple-error "expected frame"))))
(define port.main
  -> (do (set *maximum-print-sequence-size* 1000000)
         (set nova.*handler* (fn port.record))
         (port.loop (stinput))))
