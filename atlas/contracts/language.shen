\\ Contract entries use the same hole, q and shape constructors as Atlas keys.
(define ct.lookup
  I [[I P] | _] -> P
  I [_ | Rest] -> (ct.lookup I Rest)
  _ [] -> (simple-error "unbound contract variable"))

(define ct.post
  [use _ P] -> P
  [give V] -> [q V]
  [build _ A B] -> [shape (ct.post A) (ct.post B)]
  [emit _] -> hole
  [project hd A _ _] -> A
  [project tl _ B _] -> B
  [weaken _] -> hole
  _ -> (simple-error "bad proof constructor"))

(define ct.project
  Op [shape A B] Pf -> [project Op A B Pf]
  _ _ _ -> (simple-error "projection needs a proven pair"))

(define ct.prove
  C [q V] -> [give V]
  C [cons A B] -> [build cons (ct.prove C A) (ct.prove C B)]
  C [more A B] -> [build more (ct.prove C A) (ct.prove C B)]
  C [perform A] -> [emit (ct.prove C A)]
  C [Op A] -> (let P (ct.prove C A) (ct.project Op (ct.post P) P))
                where (or (= Op hd) (= Op tl))
  C X -> [use X (ct.lookup X C)] where (symbol? X)
  _ _ -> (simple-error "unsupported expression in contract"))

(define ct.code
  C [use X P] -> X where (= P (ct.lookup X C))
  _ [give V] -> [q V]
  C [build Op A B] -> [Op (ct.code C A) (ct.code C B)] where (or (= Op cons) (= Op more))
  C [emit A] -> [perform (ct.code C A)]
  C [project Op L R A] -> [Op (ct.code C A)]
    where (and (or (= Op hd) (= Op tl)) (= [shape L R] (ct.post A)))
  C [weaken A] -> (ct.code C A)
  _ _ -> (simple-error "invalid proof step"))

(define ct.check
  C E Post Pf -> (trap-error (and (= (ct.code C Pf) E) (= (ct.post Pf) Post)) (/. Ex false)))

(define ct.quiet
  [emit _] -> false
  [build _ A B] -> (and (ct.quiet A) (ct.quiet B))
  [project _ _ _ A] -> (ct.quiet A)
  [weaken A] -> (ct.quiet A)
  [use _ _] -> true
  [give _] -> true
  _ -> false)

(define ct.uses
  X [use X _] -> true
  X [build _ A B] -> (or (ct.uses X A) (ct.uses X B))
  X [project _ _ _ A] -> (ct.uses X A)
  X [weaken A] -> (ct.uses X A)
  X [emit A] -> (ct.uses X A)
  _ _ -> false)

(define ct.covered
  [] _ -> true
  [[X _] | Rest] Pf -> (and (ct.uses X Pf) (ct.covered Rest Pf)))

(define ct.close
  C [closure fresh X E] [closure [q [fresh Path]] X R] Path ->
    [capture Path X (ct.close C E R [0 | Path])]
    where (not (element? X (map (/. B (hd B)) C)))
  C E [q V] _ ->
   (let Pf (ct.synth C E [q V])
     (if (and (ct.check C E [q V] Pf) (and (ct.quiet Pf) (ct.covered C Pf))) [return Pf]
       (simple-error "effectful or incorrect constant elimination")))
  _ _ _ _ -> (simple-error "capture origin or residual mismatch"))

(define ct.edge
  C Arg [F [K]] A E R ->
   (let Spine [more Arg [q []]]
        Pf (ct.synth C Spine [shape K [q []]])
        _ (if (ct.check C Spine [shape K [q []]] Pf) pass
              (simple-error "callee precondition unproved"))
     [requires C [call F Pf [ensures K (ct.close [[A K]] E R [F])]]]))

(define ct.specialize
  S V [q W] -> [q W]
  S V [Op | Args] -> [Op | (map (/. Arg (ct.specialize S V Arg)) Args)]
  S V S -> [q V]
  _ _ X -> X)

(define ct.issue
  [[main [S X] [call F Arg]] [F [A] Body]] V
  [[main [[q V] hole]] [[[F [K]] [A] R]
   [[main [[q V] hole]] [X] [edge [F [K]] [Rest] drive]]] _] ->
    (ct.edge [[S [q V]] [X hole]] Arg [F [K]] A Body R)
    where (= Rest (ct.specialize S V Arg))
  _ _ _ -> (simple-error "unmatched call boundary"))
