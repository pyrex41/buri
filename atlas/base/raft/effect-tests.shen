\\ Effectful language with a returned curried closure. The inner function
\\ uses a lexical value captured after main has already returned.
(define fx.language
  -> (n.source
      [[main [policy input]
        [let f [call make policy input]
          [lambda arg [call use f arg]]]]
       [make [scale captured]
        [lambda x [if [< x [q 0]] [q 0]
                    [then [perform [ls [q seen] captured]]
                          [perform [ls [q emit] [+ captured [* scale x]]]]]]]]
       [use [f x] [apply f x]]]))
(define fx.save
  [K V] -> (do (set fx.*log* [[K V] | (value fx.*log*)]) (+ V 1)))
(define fx.case
  F -> (do (set fx.*log* [])
           (t.eq lazy 0 (F -1))
           (t.eq skipped [] (value fx.*log*))
           (t.eq result 18 (F 4))
           (t.eq order [[emit 17] [seen 5]] (value fx.*log*))
           (t.eq again 21 (F 5))
           (t.eq repeated [[emit 20] [seen 5] [emit 17] [seen 5]] (value fx.*log*))))
(define fx.nested
  -> (do (t.eq caught true
            (t.err (freeze (nova.handle (/. R (simple-error "expected")) (freeze (nova.perform 1))))))
         (t.eq restored 2 (nova.perform [restored 1]))))
(define fx.run
  -> (do (set fx.*log* [])
         (n.install (fx.language) main fx.raw "out/fx-raw")
         (n.link (nova.gen (fx.language)) fx.compiler "out/fx-compiler")
         (t.compare (fx.language) 3 (fx.compiler 3))
         (n.link (fx.compiler 3) fx.generated "out/fx")
         (t.eq compile-effects [] (value fx.*log*))
         (nova.handle (fn fx.save) (freeze (fx.case (fx.raw 3 5))))
         (nova.handle (fn fx.save) (freeze (fx.case (fx.generated 5))))
         (nova.handle (fn fx.save) (freeze (fx.nested)))
         (t.eq unhandled true (t.err (freeze (nova.perform 1))))
         (t.compare (raft.language) 1 (raft.compiler 1))
         (t.eq raft2 (nova.sc (raft.language) 2) (raft.compiler 2))
         (t.eq raft3 (nova.sc (raft.language) 3) (raft.compiler 3))
         (output "PASS including effects and Raft projections ~A~%" (value t.*checks*))))
(fx.run)
