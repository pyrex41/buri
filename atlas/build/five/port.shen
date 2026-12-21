\\ The local port speaks one compact array of nonnegative integers per line.
(define port.array
  In Rev N -> (let B (read-byte In)
               (cases (= B 91) (port.array In [(port.array In [] -1) | Rev] -1)
                      (= B 93) (reverse (if (= N -1) Rev [N | Rev]))
                      (= B 44) (port.array In (if (= N -1) Rev [N | Rev]) -1)
                      (and (<= 48 B) (<= B 57)) (port.array In Rev (+ (if (= N -1) 0 (* N 10)) (- B 48)))
                      true (simple-error "invalid port byte"))))
\\ The supervised port mirrors the durable log and owns volatile vote/match
\\ marks. Reset both on port loss by restarting the owning OTP member.
(define port.record
  [1 D [4 T I N Log C]] -> (port.emit [1 D [4 T I N [] C]])
  [2 | Hard] -> (do (set port.*intent* Hard) (port.emit [2]))
  R -> (port.emit R))
(define port.emit R -> (do (set port.*out* [R | (value port.*out*)]) 0))

(define port.drop
  0 X -> X
  K [_ | R] -> (port.drop (- K 1) R))
(define port.take
  0 _ -> []
  K [X | R] -> [X | (port.take (- K 1) R)])

(define port.expand
  [_ _ _ _ Len Log _] [4 T Src N Delta C Prev _] ->
    [4 T Src N (append Delta (port.drop (- Len Prev) Log)) C]
  _ M -> M)
(define port.base
  [4 _ _ _ _ _ Prev _] _ -> Prev
  _ N -> N)

(define port.reply
  [_ _ _ _ OldN OldLog _] M [[T V Role L N Log C] Marks] ->
    (let Hard (value port.*intent*)
         _ (if (or (= Hard []) (= Hard [T V N Log C])) pass (simple-error "save intent mismatch"))
         Keep (if (= OldLog Log) OldN (port.base M OldN))
         _ (set port.*state* [T V Role L N Log C])
         _ (set port.*marks* Marks)
      [[T V Role L N C] Keep (port.take (- N Keep) Log) Marks (reverse (value port.*out*))]))

(define port.do
  [I [10 S Marks]] -> (do (set port.*state* S) (set port.*marks* Marks) [1])
  [I [8 Idx K]] -> (port.step I [(value port.*state*) (value port.*marks*) [8 Idx K]])
  [I M] -> (let S (value port.*state*)
                _ (set port.*out* [])
                _ (set port.*intent* [])
                R (port.step I [S (value port.*marks*) (port.expand S M)])
             (port.reply S M R)))
(define port.loop
  In -> (let B (read-byte In)
          (cases (= B -1) done
                 (= B 10) (port.loop In)
                 (= B 91) (do (output "~S~%" (port.do (port.array In [] -1))) (port.loop In))
                 true (simple-error "invalid frame"))))
(define port.main
  -> (do (set *maximum-print-sequence-size* 1000000)
         (set nova.*handler* (fn port.record))
         (port.loop (stinput))))
