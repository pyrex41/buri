\\ Both sides run JITed KLambda. Include checksums to tie the timings to results.
(define bench.raw
  0 _ S -> S
  N Plan S -> (bench.raw (- N 1) Plan (+ S (hd (tl (t.price Plan (shen-jit.remainder N 15000)))))))
(define bench.fast
  0 S -> S
  N S -> (bench.fast (- N 1) (+ S (hd (tl (quote.run (shen-jit.remainder N 15000)))))))
(define bench.audit
  0 _ _ S -> S
  N Plan Rows S -> (bench.audit (- N 1) Plan Rows (+ S (hd (tl (t.gate Plan Rows))))))
(define bench.gate
  0 _ S -> S
  N Rows S -> (bench.gate (- N 1) Rows (+ S (hd (tl (gate.run Rows))))))
(define bench.measure
  F -> (let T (get-time run) R (thaw F) [R (- (get-time run) T)]))
(define bench.row
  Name [R A] [R B] -> (output "BENCH ~A ~A ~A ~A ~A~%" Name A B (/ A B) R)
  Name _ _ -> (error "benchmark mismatch ~S" Name))
(define bench.sample
  Name A B 0 -> done
  Name A B N -> (do (if (= 1 (shen-jit.remainder N 2))
                       (bench.row Name (bench.measure A) (bench.measure B))
                       (let Fast (bench.measure B) (bench.row Name (bench.measure A) Fast)))
                    (bench.sample Name A B (- N 1))))
(define bench.rows
  0 -> []
  N -> [[(if (= 0 (shen-jit.remainder N 73)) 501 200) (shen-jit.remainder (* N 11) 540)] | (bench.rows (- N 1))])
(define bench.run
  -> (let Plan (quote.plan) Policy (gate.policy) Rows (bench.rows 1000)
       (do (bench.raw 50000 Plan 0) (bench.fast 50000 0)
           (bench.audit 500 Policy Rows 0) (bench.gate 500 Rows 0)
           (bench.sample quote (freeze (bench.raw 5000000 Plan 0)) (freeze (bench.fast 5000000 0)) 7)
           (bench.sample gate (freeze (bench.audit 20000 Policy Rows 0)) (freeze (bench.gate 20000 Rows 0)) 7))))
(bench.run)
