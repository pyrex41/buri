\\ These KB premises are local to the synthetic plan.
(set buri.*steps* (buri.cost.discover
 [[all x [x = x]]
  [all x [all y [[x = y] => [y = x]]]]
  (buri.cost.transitivity)
  [[a = c] => [p c]]
  [a = b] [b = c]]
 [p c] [a = b]))
