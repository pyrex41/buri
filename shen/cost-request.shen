\\ CoST plan for the normalization used by RequestBridge's guarded capacity goal.
\\ CoST sees two explicit equalities and proposes only transitivity; it does not
\\ decide the arithmetic guard or prove a word no-wrap fact.
(define buri.request.plan
  -> (buri.cost.discover
       [[all x [x = x]] (buri.cost.symmetry) (buri.cost.transitivity)
        [[a = c] => [p c]] [a = b] [b = c]]
       [a = c]
       [[a = b] [b = c]]))
(set buri.request.*steps* (buri.request.plan))
(buri.cost.emit (value buri.request.*steps*))
