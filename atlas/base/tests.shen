(define t.min A B -> (if (< A B) A B))
(define t.max A B -> (if (< A B) B A))
(define t.eq
  K A B -> (if (= A B) (set t.*checks* (+ 1 (value t.*checks*))) (error "FAIL ~S" K)))
(define t.err
  F -> (trap-error (do (thaw F) false) (/. E true)))
(set t.*checks* 0)
(define t.compare
  I P Compiled ->
  (do (t.eq second (nova.sc (n.online) I) (nova.gen I))
      (t.eq first (nova.sc I P) Compiled)))

(define t.loop
  0 -> done
  N -> (let U (shen-jit.remainder (* N 2789) 18013)
            Expected (+ (* 4 (t.max 0 (- (t.min 1000 U) 100)))
                       (+ (* 2 (t.max 0 (- (t.min 10000 U) 1000))) (t.max 0 (- U 10000))))
            _ (t.eq tariff [1900 Expected] (quote.run U))
            _ (t.eq original (t.price (quote.plan) U) (quote.run U))
            _ (t.eq stack N (length (stack.run N)))
          (t.loop (- N 1))))
(define t.rows
  0 -> []
  N -> [[(+ 450 (shen-jit.remainder (* N 31) 55)) (shen-jit.remainder (* N 17) 505)] | (t.rows (- N 1))])
(define t.gates
  0 -> done
  N -> (let R (t.rows N)
         (do (t.eq gate (t.gate (gate.policy) R) (gate.run R)) (t.gates (- N 1)))))

\\ A new program the compiler generator has never seen. Generalizing the
\\ second field must retain 7 in the first projection of the constructor.
(define t.shape
  -> (n.source [[main [k n] [call loop n [cons k [q 0]]]]
      [loop [n p] [if [= n [q 0]] [hd p]
                   [call loop [- n [q 1]] [cons [hd p] [+ [tl p] [q 1]]]]]]]))
(define t.neg
  -> (n.source [[main [k n] [call loop n k]]
      [loop [n v] [if [= n [q 0]] v [call loop [- n [q 1]] [- v [q 1]]]]]]))
(define t.strict
  -> (n.source [[main [k x] [if [= x [q 0]] k [call ignore [hd [q []]]]]]
                [ignore [bad] [q 13]]]))
(define t.mut
  -> (n.source [[main [a n] [call evenp a n]]
       [evenp [a n] [if [= n [q 0]] a [call oddp a [- n [q 1]]]]]
       [oddp [a n] [if [= n [q 0]] [q odd] [call evenp a [- n [q 1]]]]]]))
(define t.test
  -> (do (t.compare (gate.language) (gate.policy) (gate.compiler (gate.policy)))
         (t.compare (quote.language) (quote.plan) (quote.compiler (quote.plan)))
         (t.compare (stack.language) token (stack.compiler token))
         (n.install (quote.language) main t.price "out/price-baseline")
         (n.install (gate.language) main t.gate "out/gate-baseline")
         (t.loop 1000)
         (t.gates 200)
         (n.link (nova.gen (t.shape)) t.cc "out/shape-compiler")
         (t.compare (t.shape) 7 (t.cc 7))
         (stage.recursive (t.cc 7) t.run "shape")
         (t.eq shape 7 (t.run 10000))
         (stage.recursive (nova.sc (t.neg) -1) t.down "negative")
         (t.eq decreasing -1001 (t.down 1000))
         (n.link (nova.sc (t.strict) 8) t.safe "out/strict")
         (t.eq lazy 8 (t.safe 0))
         (t.eq strict true (t.err (freeze (t.safe 1))))
         (n.link (nova.sc (t.mut) even) t.parity "out/mutual")
         (t.eq odd odd (t.parity 101))
         (t.eq even even (t.parity 202))
         (t.eq large 50000 (length (stack.run 50000)))
         (output "PASS ~A assertions~%" (value t.*checks*))))
(t.test)
