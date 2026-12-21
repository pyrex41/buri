\\ Work on evaluated values. Removing computations additionally requires a purity proof.
(define ct.fits
  hole _ -> true
  [q X] V -> (= X V)
  [shape A B] [X | Y] -> (and (ct.fits A X) (ct.fits B Y))
  _ _ -> false)

(define ct.retain
  [] [] -> []
  [[q X] | Ks] [X | Vs] -> (ct.retain Ks Vs)
  [K | Ks] [V | Vs] -> [V | (ct.retain Ks Vs)] where (ct.fits K V)
  _ _ -> (simple-error "key mismatch"))

(define ct.restore
  [] [] -> []
  [[q X] | Ks] Vs -> [X | (ct.restore Ks Vs)]
  [K | Ks] [V | Vs] -> [V | (ct.restore Ks Vs)] where (ct.fits K V)
  _ _ -> (simple-error "retained argument mismatch"))
