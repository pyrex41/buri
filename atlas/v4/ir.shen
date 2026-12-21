\\ Classify on the lexical source, before any driving. Each closed
\\ occurrence lives in its own zero-argument function, hence one key.
(define alloc.walk
  [q V] _ _ S -> [[q V] S]
  [lambda X B] Vs P [I Ds] ->
    (let A (n.site-name I P) F (hd A)
         R (alloc.walk B [X] P [(hd (tl A)) Ds])
         S (hd (tl R))
         D [F [] (n.site-body 16 [closure shared X (hd R)])]
      [[call F] [(hd S) [D | (hd (tl S))]]])
    where (not (n.captures Vs [lambda X B]))
  [lambda X B] Vs P S ->
    (let R (alloc.walk B [X | Vs] P S)
      [[closure fresh X (hd R)] (hd (tl R))])
  [Op | Args] Vs P S ->
    (let R (alloc.args Args Vs P S) [[Op | (hd R)] (hd (tl R))])
  X _ _ S -> [X S])
(define alloc.args
  [] _ _ S -> [[] S]
  [X | Xs] Vs P S ->
    (let A (alloc.walk X Vs P S)
         B (alloc.args Xs Vs P (hd (tl A)))
      [[(hd A) | (hd B)] (hd (tl B))]))
(define alloc.defs
  [] _ [_ Ds] -> (reverse Ds)
  [[F Vs B] | Ds] P S ->
    (let A (alloc.walk B Vs P S)
      [[F Vs (hd A)] | (alloc.defs Ds P (hd (tl A)))]))
(define alloc.source
  Ds -> (let P (map (fn n.def) Ds)
    (if (and (= (n.arity main P) 2) (n.unique (map (/. D (hd D)) P)) (n.well P P))
        (alloc.defs P P [0 []]) (simple-error "invalid allocation source"))))

\\ Change the lambda case of the driver as program data. Collection treats
\\ the header as quoted data, even when an origin ends in a reserved name.
(define alloc.rewrite
  [q V] -> [q V]
  [if [= [hd x] [q lambda]] [call abstraction | _] Other] ->
    [if [= [hd x] [q closure]]
      [call abstraction [b x] [c x] path
        [call drive [e x] [cons [c x] names] [cons [q hole] pats] hist [cons [q 0] path]]]
      Other]
  [A | As] -> [(alloc.rewrite A) | (alloc.rewrite As)]
  X -> X)
(define alloc.rule
  [drive Args B] -> [drive Args (alloc.rewrite B)]
  [abstraction _ _] ->
    [abstraction [policy binder path child]
      [cons [ls [q closure] [ls [q q] [ls policy path]] binder [hd child]]
            [ls [q origin] path policy [tl child]]]]
  D -> D)
(define alloc.online
  -> (alloc.source (append (n.control) (append (map (fn alloc.rule) (n.drive))
         (append (n.general) (n.shapes))))))
(define alloc.boot -> (n.install (alloc.online) main nova.sc "out/sc"))

\\ Lower an explicit fresh node through a private lexical slot. Choose a
\\ binder outside the enclosing scope. The marker has no observable effects.
(define alloc.marker
  I Vs -> (let V (intern (cn "nova.slot" (str I)))
             (if (element? V Vs) (alloc.marker (+ I 1) Vs) V)))
(define alloc.lower
  [q V] _ -> [q V]
  [closure [q [shared Path]] X B] Vs ->
    [lambda X (alloc.lower B [X | Vs])] where (cons? Path)
  [closure [q [fresh Path]] X B] Vs ->
    (let V (alloc.marker 0 [X | Vs])
       [slot V [lambda X [then V (alloc.lower B [X V | Vs])]]])
    where (cons? Path)
  [closure | _] _ -> (simple-error "invalid allocation header")
  [lambda | _] _ -> (simple-error "unclassified lambda")
  [view P B] Vs -> [view P (alloc.lower B Vs)]
  [edge K As Why] Vs -> [edge K (map (/. A (alloc.lower A Vs)) As) Why]
  [Op | Args] Vs -> [Op | (map (/. A (alloc.lower A Vs)) Args)]
  X _ -> X)
(define alloc.row
  [K Vs B] -> [K Vs (alloc.lower B Vs)])
\\ Compute recursive successful-return claims without evaluating operands.
(define ct.infer
  [q X] -> [q X]
  [cons X Y] -> [shape (ct.infer X) (ct.infer Y)]
  _ -> hole)
(define ct.spine
  [] -> [q []]
  [A | As] -> [shape (ct.infer A) (ct.spine As)])
(define ct.edges
  [q _] -> []
  [closure _ _ A] -> (ct.edges A)
  [edge K Xs _] -> [[K (ct.spine Xs)] | (ct.args Xs)]
  [_ | Xs] -> (ct.args Xs)
  _ -> [])
(define ct.args
  [] -> []
  [X | Xs] -> (append (ct.edges X) (ct.args Xs)))
(define ct.rows
  [] [] -> []
  [[K Vs Y] | Rs] [C | Cs] -> [[K Vs Y C (ct.edges Y)] | (ct.rows Rs Cs)]
  _ _ -> (simple-error "unpaired driver evidence"))
(define ct.emit
  File [Entry Rs Cs] ->
   (write-to-file (cn "out/" (cn File ".rows")) (make-string "~R~%" [Entry (ct.rows Rs Cs)])))

(define alloc.build
  [Entry Defs Proofs] Name Stem Require ->
   (let _ (write-to-file (cn "out/" (cn Stem ".ir")) (make-string "~R~%" [Entry Defs]))
        _ (write-to-file (cn "out/" (cn Stem ".proof")) (make-string "~R~%" [atlas-v4 Entry Proofs]))
        _ (ct.emit Stem [Entry Defs Proofs])
        Rows (map (fn alloc.row) Defs)
        N (stage.build [Entry Rows] Name Stem Require)
        Meta (map (fn cert.row) Rows)
        _ (write-to-file (cn "out/" (cn Stem ".cert")) (make-string "~R~%" [atlas-v1 Name Meta]))
      N) where (= (length Defs) (length Proofs))
  _ _ _ _ -> (simple-error "missing allocation derivation"))
