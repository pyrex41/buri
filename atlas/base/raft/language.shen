\\ Named selectors compile to ordinary list projections. State has seven
\\ fields. The wire event header is [kind term sender ...].
(define r.field
  F [F | _] X -> [hd X]
  F [_ | Fs] X -> (r.field F Fs [tl X]))
(define r.expr
  [q V] -> [q V]
  [all] -> [q true]
  [all X | Xs] -> [if (r.expr X) (r.expr [all | Xs]) [q false]]
  [any] -> [q false]
  [any X | Xs] -> [if (r.expr X) [q true] (r.expr [any | Xs])]
  [F X] -> (r.field F [term vote role leader size log committed] (r.expr X))
            where (element? F [term vote role leader size log committed])
  [F | Xs] -> [F | (map (fn r.expr) Xs)]
  X -> X)
(define r.def [F Vs B] -> [F Vs (r.expr B)])

\\ Fixed membership of three. One other vote or durable replication
\\ acknowledgement is sufficient. The log is newest first.
(define r.common
 -> [[main [id input]
      [if [= [hd [b input]] [q 8]]
         [call lookup [c [b input]] [call drop [- [size [hd input]] [b [b input]]] [log [hd input]]]]
         [call dispatch id [hd input] [b input]]]]
    [lookup [key xs]
      [if [= xs [q []]] [q [0 0]]
       [let row [hd xs]
        [if [all [= [c row] key] [any [= [b row] [q 1]] [= [b row] [q 2]]]]
         [if [= [b row] [q 2]] [q [0 0]] [ls [q 1] [e row]]]
         [call lookup key [tl xs]]]]]]
    [dispatch [id s m]
      [if [= [hd m] [q 0]] [call election id s]
       [if [= [hd m] [q 1]]
        [if [= [role s] [q 2]] [then [call broadcast id s] s] s]
        [if [= [hd m] [q 6]]
         [if [= [role s] [q 2]] [call append-local id s [b m]] s]
         [if [< [b m] [term s]]
          [then [perform [ls [q 1] [c m] [ls [q 7] [term s] id]]] s]
          [if [< [term s] [b m]]
           [call route id [ls [b m] [q 0] [q 0] [q 0] [size s] [log s] [committed s]] m]
           [call route id s m]]]]]]]
    [route [id s m]
      [if [= [hd m] [q 2]] [call request id s m]
       [if [= [hd m] [q 3]]
        [if [= [role s] [q 1]]
         [call append-local id s [q [0 0 0]]] s]
        [if [= [hd m] [q 4]] [call replicate id s m]
         [if [= [hd m] [q 5]] [call advance s [e m]] s]]]]]
    [broadcast [id s]
      [perform [ls [q 1] [q 0] [ls [q 4] [term s] id [size s] [log s] [committed s]]]]]
    [last-term [xs] [if [cons? xs] [hd [hd xs]] [q 0]]]
    [drop [k xs] [if [< [q 0] k] [call drop [- k [q 1]] [tl xs]] xs]]
    [finish [s notify]
      [then [perform [ls [q 2] [term s] [vote s] [size s] [log s] [committed s]]]
            [then [apply notify s] s]]]])

(define r.elections
 -> [[election [id s]
      [call finish [ls [+ [term s] [q 1]] id [q 1] [q 0] [size s] [log s] [committed s]]
        [lambda ns
          [then [perform [q [0]]]
                [perform [ls [q 1] [q 0] [ls [q 2] [term ns] id [size ns] [call last-term [log ns]]]]]]]]]
     [request [id s m]
      [let last [call last-term [log s]]
       [if [all [any [= [vote s] [q 0]] [= [vote s] [c m]]]
                [any [< last [fifth m]] [all [= last [fifth m]] [< [size s] [+ [e m] [q 1]]]]]]
        [call finish [ls [term s] [c m] [q 0] [q 0] [size s] [log s] [committed s]]
         [lambda ns
          [then [perform [q [0]]]
                [perform [ls [q 1] [c m] [ls [q 3] [term ns] id]]]]]]
        s]]]])

(define r.replication
 -> [[append-local [id s command]
       [call finish [ls [term s] [vote s] [q 2] id [+ [size s] [q 1]]
                        [cons [cons [term s] command] [log s]] [committed s]]
          [lambda ns [call broadcast id ns]]]]
     [advance [s idx]
       [if [all [= [role s] [q 2]] [< [committed s] idx] [< idx [+ [size s] [q 1]]]
                [= [term s] [call last-term [call drop [- [size s] idx] [log s]]]]]
        [ls [term s] [vote s] [role s] [leader s] [size s] [log s] idx] s]]
     [replicate [id s m]
       [then [perform [q [0]]]
        [call merge id s [c m] [e m] [fifth m] [hd [tl [tl [tl [tl [tl m]]]]]]]]]
     [merge [id s src n entries commit]
       [if [all [< n [size s]] [= entries [call drop [- [size s] n] [log s]]]]
        [call accept id s src [size s] [log s] n commit]
        [if [all [< [committed s] [+ n [q 1]]]
                 [= [call drop [- n [committed s]] entries]
                    [call drop [- [size s] [committed s]] [log s]]]]
         [call accept id s src n entries n commit]
         [simple-error [q "committed prefix conflict"]]]]]
     [accept [id s src n entries matched commit]
       [call finish [ls [term s] [vote s] [q 0] src n entries
                        [if [< [committed s] commit] commit [committed s]]]
        [lambda ns [perform [ls [q 1] src [ls [q 5] [term ns] id matched]]]]]]])

(define raft.language
  -> (n.source (map (fn r.def) (append (r.common) (append (r.elections) (r.replication))))))
