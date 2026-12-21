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

(defdata suspension [read-packet evidence] [capture-at int suspension])
(defverified force-packet
  [read-packet E] -> (concrete E)
  [capture-at I S] -> (force-packet S))
(defverified promised
  [read-packet E] -> (pattern-of E)
  [capture-at I S] -> (promised S))
(anvil.verify-law capture-reconstruction
  [all s [[materialize [promised s] [force-packet s]] = [force-packet s]]] [])
