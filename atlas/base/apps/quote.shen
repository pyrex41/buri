(define quote.show
  N [Base Usage] ->
    (output "~A units    base ~A    usage ~A    total ~A~%"
            N (cli.money Base) (cli.money Usage) (cli.money (+ Base Usage))))

(define quote.many
  [] -> done
  [X | Xs] -> (let N (cli.number X)
                (do (quote.show N (quote.run N)) (quote.many Xs))))

(define quote.main
  -> (let Args (tl (value *argv*))
       (if (= Args []) (output "Usage: quote UNITS [UNITS ...]~%")
           (quote.many Args))))
