\\ Untrusted CLI text is parsed as decimal bytes. Never pass it to eval.
(define cli.digit
  B N -> (+ (* N 10) (- B 48)) where (and (<= 48 B) (<= B 57) (< N 100000000))
  _ _ -> (simple-error "expected a decimal integer from 0 to 999999999"))

(define cli.dec
  "" N -> N
  S N -> (cli.dec (tlstr S) (cli.digit (string->n S) N)))

(define cli.number
  "" -> (simple-error "empty integer")
  S -> (cli.dec S 0))

(define cli.money
  N -> (let C (shen-jit.remainder N 100)
          (make-string "$~A.~A~A" (/ (- N C) 100) (if (< C 10) "0" "") C)))
