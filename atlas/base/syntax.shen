(set *maximum-print-sequence-size* 1000000)
\\ First-order Shen syntax. Expansions here are only syntactic sugar.
(define n.list
  [] -> [q []]
  [X | Xs] -> [cons (n.expand X) (n.list Xs)])

(define n.expand
  [q V] -> [q V]
  [let V A B] -> [apply [lambda V (n.expand B)] (n.expand A)]
  [ls | Xs] -> (n.list Xs)
  [b X] -> (n.expand [hd [tl X]])
  [c X] -> (n.expand [hd [tl [tl X]]])
  [e X] -> (n.expand [hd [tl [tl [tl X]]]])
  [fifth X] -> (n.expand [hd [tl [tl [tl [tl X]]]]])
  [H | Args] -> [H | (map (fn n.expand) Args)]
  X -> X)

(define n.def
  [F Vs B] -> [F Vs (n.expand B)])
(define n.core-source
  Ds -> (let P (map (fn n.def) Ds)
         (if (and (= (n.arity main P) 2) (n.unique (map (/. D (hd D)) P)) (n.well P P))
             (map (n.pin-def (n.exports P P)) P) (simple-error "bad core program, binding or arity"))))

(define n.unique
  [] -> true
  [X | Xs] -> (and (symbol? X) (not (element? X Xs)) (n.unique Xs))
  _ -> false)

(define n.arity
  F [[F Vs _] | _] -> (length Vs)
  F [_ | Ds] -> (n.arity F Ds)
  _ [] -> -1)

(define n.valid-all
  [] _ _ -> true
  [X | Xs] V P -> (and (n.valid X V P) (n.valid-all Xs V P))
  _ _ _ -> false)

(define n.valid
  [q _] _ _ -> true
  [lambda X Body] V P -> (and (symbol? X) (n.valid Body [X | V] P))
  [call F | Args] V P -> (and (= (length Args) (n.arity F P)) (n.valid-all Args V P))
  [if G T E] V P -> (n.valid-all [G T E] V P)
  [Op A] V P -> (and (element? Op [hd tl number? cons? simple-error perform]) (n.valid A V P))
  [Op A B] V P -> (and (element? Op [cons + - * < = apply then]) (n.valid-all [A B] V P))
  X V _ -> (element? X V))

(define n.well
  [] _ -> true
  [[_ Vs B] | Ds] P -> (and (n.unique Vs) (n.valid B Vs P) (n.well Ds P)))

\\ A known capture can disappear during driving. Shen/JIT shares a closed
\\ lambda, so keep a lexical binding when the closure can escape.
(define n.free-in
  V [q _] -> false
  V [lambda X Body] -> (and (not (= X V)) (n.free-in V Body))
  V [call _ | Args] -> (n.free-args V Args)
  V [_ | Args] -> (n.free-args V Args)
  V X -> (= X V))
(define n.free-args
  _ [] -> false
  V [A | As] -> (or (n.free-in V A) (n.free-args V As)))

\\ A parameter used solely as the operator of apply cannot expose identity.
(define n.exposed
  V [apply V A] -> (n.exposed V A)
  V [q _] -> false
  V [lambda X Body] -> (and (not (= X V)) (n.exposed V Body))
  V [call _ | Args] -> (n.exposed-args V Args)
  V [_ | Args] -> (n.exposed-args V Args)
  V X -> (= X V))
(define n.exposed-args
  _ [] -> false
  V [A | As] -> (or (n.exposed V A) (n.exposed-args V As)))
(define n.signature
  F [[F Params Body] | _] -> [Params Body]
  F [_ | Ds] -> (n.signature F Ds))
\\ Even a discarded procedure can shift the next escaping handle.
\\ Detect value-position lambdas before inserting administrative bindings.
(define n.exports
  [] _ -> false
  [[_ _ B] | Ds] P -> (or (n.escapes B P true) (n.exports Ds P)))
(define n.escapes-args
  [] [] _ _ -> false
  [A | As] [X | Xs] B P ->
    (or (n.escapes A P (n.exposed X B)) (n.escapes-args As Xs B P)))
(define n.escapes
  [q _] _ _ -> false
  [lambda _ B] P Esc -> (or Esc (n.escapes B P true))
  [apply F A] P _ -> (or (n.escapes F P false) (n.escapes A P true))
  [call F | Args] P _ ->
    (let S (n.signature F P)
      (n.escapes-args Args (hd S) (hd (tl S)) P))
  [_ | Args] P _ -> (n.escapes-list Args P)
  _ _ _ -> false)
(define n.escapes-list
  [] _ -> false
  [A | As] P -> (or (n.escapes A P true) (n.escapes-list As P)))

\\ Bind each free slot once. The outside operator is closed, and the
\\ intermediate operators refer to slots already bound dynamically.
(define n.pin-all
  [] L -> L
  [V | Vs] L -> (n.pin-all Vs [apply [lambda V L] V])
    where (and (not (element? V Vs)) (n.free-in V L))
  [_ | Vs] L -> (n.pin-all Vs L))
\\ Below a pinned lambda all outer slots are already dynamic. Keep
\\ one lexical anchor in case driving deletes a dead conditional arm.
(define n.keep-capture
  [] L -> L
  [V | _] L -> [apply [lambda V (n.anchor V L V)] V] where (n.free-in V L)
  [_ | Vs] L -> (n.keep-capture Vs L))
(define n.pin
  [q V] _ _ -> [q V]
  [lambda X B] Vs Protect ->
    (let L [lambda X (n.pin B [X | Vs] (if (= Protect false) false nested))]
      (cond ((= Protect nested) (n.keep-capture Vs L))
            (Protect (n.pin-all Vs L))
            (true L)))
  [call F | Args] Vs Protect ->
    [call F | (map (/. A (n.pin A Vs Protect)) Args)]
  [Op | Args] Vs Protect -> [Op | (map (/. A (n.pin A Vs Protect)) Args)]
  X _ _ -> X)
(define n.pin-def
  Protect [F Vs B] -> [F Vs (n.pin B Vs Protect)])

\\ Give each outermost closed lambda a private nullary definition.
\\ All callers specialize that definition at the same empty key. Thread
\\ [next helpers] explicitly so numbering is deterministic and reentrant.
(define n.site-name
  I P -> (let F (intern (cn "nova.site" (str I)))
          (if (= (n.arity F P) -1) [F (+ I 1)] (n.site-name (+ I 1) P))))

(define n.captures
  [] _ -> false
  [V | Vs] L -> (or (n.free-in V L) (n.captures Vs L)))

\\ shen-jit v0.21 copies even closed lambdas when inlining. Its
\\ largest untyped leaf is 48 nodes. Each discarded literal adds three
\\ (do, 0, list terminator). No allocation or effect in the prefix.
(define n.site-body
  0 L -> L
  K L -> [then [q 0] (n.site-body (- K 1) L)])

\\ If driving removes the only reference to a captured variable in a
\\ dead branch, retain a read of the pinned parameter before the body.
(define n.branching
  [q _] -> false
  [if _ _ _] -> true
  [A | B] -> (or (n.branching A) (n.branching B))
  _ -> false)

(define n.anchor
  V [lambda X [then V B]] V -> [lambda X [then V B]]
  V [lambda X B] V -> [lambda X [then V B]]
    where (and (n.branching B) (n.free-in V [lambda X B]))
  _ B _ -> B)

\\ A literal operator of apply cannot escape. Retain its lexical scope
\\ while recursively sharing any closed sites in its body.
(define n.share-expr
  [q D] _ _ S -> [[q D] S]
  [apply [lambda X B] Arg] Vs P S ->
    (let A (n.share-expr (n.anchor X B Arg) [X | Vs] P S)
         C (n.share-expr Arg Vs P (hd (tl A)))
      [[apply [lambda X (hd A)] (hd C)] (hd (tl C))])
  [lambda X B] Vs P [I Ds] ->
    (let A (n.site-name I P) F (hd A)
      [[call F] [(hd (tl A)) [[F [] (n.site-body 16 [lambda X B])] | Ds]]])
    where (not (n.captures Vs [lambda X B]))
  [lambda X B] Vs P S ->
    (let A (n.share-expr B [X | Vs] P S)
      [[lambda X (hd A)] (hd (tl A))])
  [Op | Xs] Vs P S ->
    (let A (n.share-args Xs Vs P S) [[Op | (hd A)] (hd (tl A))])
  X _ _ S -> [X S])

(define n.share-args
  [] _ _ S -> [[] S]
  [X | Xs] Vs P S ->
    (let A (n.share-expr X Vs P S)
         B (n.share-args Xs Vs P (hd (tl A)))
      [[(hd A) | (hd B)] (hd (tl B))]))

(define n.share-defs
  [] _ [_ Ds] -> (reverse Ds)
  [[F Vs Body] | Rest] P S ->
    (let A (n.share-expr Body Vs P S)
      [[F Vs (hd A)] | (n.share-defs Rest P (hd (tl A)))]))

(define n.source
  Ds -> (let P (n.core-source Ds) (n.share-defs P P [0 []])))
