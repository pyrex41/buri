\\ Only local search rules. HOL4 rebuilds their effects by primitive inference.
(define buri.wave.transport
  -> [all x [all y [[[x = y] & [p x]] => [p y]]]])

(define buri.wave.emit-step
  [Rule [X = Y]] [Y = X] ->
    (output "WAVE SYM ~A ~A~%" X Y) where (= Rule (buri.cost.symmetry))
  [Rule [Y = Z] [X = Y]] [X = Z] ->
    (output "WAVE TRANS ~A ~A ~A~%" X Y Z) where (= Rule (buri.cost.transitivity))
  [Rule [X = Y] [Y = Z]] [X = Z] ->
    (output "WAVE TRANS ~A ~A ~A~%" X Y Z) where (= Rule (buri.cost.transitivity))
  [[[X = Y] => [[f X] = [f Y]]] [X = Y]] [[f X] = [f Y]] ->
    (output "WAVE CONG ~A ~A~%" X Y)
  [Rule [p X] [X = Y]] [p Y] ->
    (output "WAVE TRANSPORT ~A ~A~%" X Y) where (= Rule (buri.wave.transport))
  [Rule [X = Y] [p X]] [p Y] ->
    (output "WAVE TRANSPORT ~A ~A~%" X Y) where (= Rule (buri.wave.transport))
  _ _ -> (simple-error "unsupported wave step"))

(define buri.wave.emit
  [] -> true
  [[_ Slice Claim] | Rest] ->
    (do (buri.wave.emit-step Slice Claim) (buri.wave.emit Rest)))

(define buri.wave.search
  Facts Goal ->
    (let KB (append [[all x [x = x]] (buri.cost.symmetry) (buri.cost.transitivity)] Facts)
         Steps (buri.cost.discover KB Goal (hd Facts))
      (buri.wave.emit Steps)))

(define buri.wave.run
  1 -> (buri.wave.search [[a = b]] [b = a])
  2 -> (buri.wave.search [[a = b] [c = b]] [a = c])
  3 -> (buri.wave.search [[b = a] [b = c]] [a = c])
  4 -> (buri.wave.search [[a = b] [b = c]] [c = a])
  5 -> (buri.wave.search [[a = b] [[a = b] => [[f a] = [f b]]]] [[f a] = [f b]])
  6 -> (buri.wave.search [[a = b] [b = c] [[a = c] => [[f a] = [f c]]]] [[f a] = [f c]])
  7 -> (buri.wave.search [[a = b] [b = c] [c = d]] [a = d])
  8 -> (buri.wave.search [[a = b] [c = b] [d = c]] [a = d])
  9 -> (buri.wave.search [[a = b] [p a] (buri.wave.transport)] [p b])
  10 -> (buri.wave.search [[a = b] [b = c] [p a] (buri.wave.transport)] [p c]))
