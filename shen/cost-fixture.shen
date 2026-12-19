\\ These KB premises are local to the synthetic plan.
(set buri.*steps* (buri.cost.discover
 [[all x [x = x]]
  (buri.cost.symmetry)
  (buri.cost.transitivity)
  [[a = c] => [p c]]
  [a = b] [b = c]]
 [p c] [a = b]))
