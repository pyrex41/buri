\\ These KB premises are local to the synthetic plan.
(set buri.*steps* (buri.cost.discover
 [[all x [x = x]]
  (buri.cost.symmetry)
  (buri.cost.transitivity)
  [middle = last] [middle = first]
  [[first = last] => [holds last]]]
 [holds last] [middle = first]))
