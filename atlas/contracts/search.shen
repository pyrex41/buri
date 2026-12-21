\\ Enumerate one explicit weakening at each derivation node.
(define ct.choices
  Ps -> (append Ps (map (/. P [weaken P]) Ps)))

(define ct.cross
  Op [] Bs -> []
  Op [A | As] Bs ->
    (append (map (/. B [build Op A B]) Bs) (ct.cross Op As Bs)))

(define ct.select
  Op P [shape A B] -> [[project Op A B P]]
  _ _ _ -> [])

(define ct.projections
  Op [] -> []
  Op [P | Ps] -> (append (ct.select Op P (ct.post P)) (ct.projections Op Ps)))

(define ct.fetch
  [] X -> []
  [[X K] | _] X -> [[use X K]]
  [_ | Cs] X -> (ct.fetch Cs X))

(define ct.search
  C [q V] -> (ct.choices [[give V]])
  C [more A B] -> (ct.choices (ct.cross more (ct.search C A) (ct.search C B)))
  C [cons A B] -> (ct.choices (ct.cross cons (ct.search C A) (ct.search C B)))
  C [perform A] -> (ct.choices (map (/. P [emit P]) (ct.search C A)))
  C [hd A] -> (ct.choices (ct.projections hd (ct.search C A)))
  C [tl A] -> (ct.choices (ct.projections tl (ct.search C A)))
  C X -> (ct.choices (ct.fetch C X)) where (symbol? X)
  _ _ -> [])

(define ct.pick
  C E K [] -> []
  C E K [P | Ps] -> (if (ct.check C E K P) [P] (ct.pick C E K Ps)))

(define ct.solve
  C E K -> (ct.pick C E K (ct.search C E)))

(define ct.require
  [P] -> P
  [] -> (simple-error "contract synthesis failed"))

(define ct.synth
  C E K -> (ct.require (ct.solve C E K)))
