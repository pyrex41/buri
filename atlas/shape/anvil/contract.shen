(defdata payload [scalar int] [duo payload payload])
(defdata evidence [unknown payload] [fixed payload] [paired evidence evidence])
(defdata descriptor [wild int] [exact payload] [product descriptor descriptor])

(defverified concrete
  [unknown X] -> X
  [fixed X] -> X
  [paired A B] -> [duo (concrete A) (concrete B)])

(defverified pattern-of
  [unknown X] -> [wild 0]
  [fixed X] -> [exact X]
  [paired A B] -> [product (pattern-of A) (pattern-of B)])

(defverified packet-head
  [duo A B] -> A
  [scalar X] -> [scalar X])

(defverified packet-tail
  [duo A B] -> B
  [scalar X] -> [scalar X])

(defverified materialize
  [wild I] V -> V
  [exact X] V -> X
  [product A B] V -> [duo (materialize A (packet-head V)) (materialize B (packet-tail V))])

(anvil.verify-law reconstruct
  [all e [[materialize [pattern-of e] [concrete e]] = [concrete e]]] [])

(anvil.verify-law known-head
  [all x [all e [[packet-head [concrete [paired [fixed x] e]]] = x]]] [])
