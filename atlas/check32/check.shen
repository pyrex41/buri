\\ Only the pinned selector and collector are installed. Never install a supplied row.
(define cc.bind
 Name Target -> (let A (intern "A") B (intern "B") C (intern "C")
   (eval-kl [defun Name [A B C] [Target A B C]])))
(define cc.boot
 -> (do (n.install (alloc.online) main cc.unused "out/check-driver")
        (cc.bind cc.select (n.get select (value n.*names*)))
        (cc.bind cc.collect (n.get collect (value n.*names*))) true))

(define cc.pattern
 hole -> true
 [q _] -> true
 [shape A B] -> (and (cc.pattern A) (cc.pattern B))
 _ -> false)
(define cc.pats
 [] [] -> true
 [_ | Ns] [P | Ps] -> (and (cc.pattern P) (cc.pats Ns Ps))
 _ _ -> false)
(define cc.key
 [[F Ns _] | _] [F Ps] -> (cc.pats Ns Ps)
 [_ | Ds] K -> (cc.key Ds K)
 _ _ -> false)
(define cc.history
 _ [] -> true
 P [K | H] -> (and (cc.key P K) (cc.history P H))
 _ _ -> false)
(define cc.path
 [] _ _ -> []
 [_ | _] K [] -> [K]
 P K H -> (if (< (length H) (length P)) [K | H] []))

(define cc.edges
 Y -> (cc.collect Y [] []))
(define cc.cover
 [] _ -> true
 [[K []] | Tail] Keys -> (and (element? K Keys) (cc.cover Tail Keys))
 _ _ -> false)
(define cc.rows
 _ _ _ [] [] [] Seen -> Seen
 P Root Keys [[K V Y] | Rs] [C | Ds] [[K H] | Ws] Seen ->
 (and (cc.key P K) (cc.history P H)
      (= [K V Y C] (cc.select P K (cc.path P K H)))
      (cc.cover (cc.edges Y) Keys)
      (cc.rows P Root Keys Rs Ds Ws (or Seen (and (= K Root) (= H [])))))
 _ _ _ _ _ _ _ -> false)
(define cc.distinct
 [] -> true
 [K | Ks] -> (and (not (element? K Ks)) (cc.distinct Ks)))
(define cc.verify
 P S R D Ws ->
 (trap-error
    (let Keys (map (fn hd) Ws)
      (and (cc.distinct Keys)
           (cc.rows P [main [[q S] hole]] Keys R D Ws false)))
    (/. Err false)))

\\ Extract a history tape from the supplied graph in driver discovery order.
\\ This pass is untrusted. cc.verify replays every row, including all origins.
(define cc.lookup
 K [[K | V] | _] -> [K | V]
 K [_ | Tail] -> (cc.lookup K Tail)
 _ [] -> [])
(define cc.walk
 [] _ Seen -> Seen
 [[K H] | Rest] Rows Seen -> (cc.walk Rest Rows Seen) where (cons? (cc.lookup K Seen))
 [[K H] | Rest] Rows Seen ->
 (let Row (cc.lookup K Rows)
      More (cc.collect (hd (tl (tl Row))) [K | H] Rest)
   (cc.walk More Rows [[K H] | Seen])))
(define cc.tape
 S R ->
 (let Hist (cc.walk [[[main [[q S] hole]] []]] R [])
   (map (/. Row (cc.lookup (hd Row) Hist)) R)))
(define cc.check
 P S R D -> (trap-error (cc.verify P S R D (cc.tape S R)) (/. Err false)))
(define cc.files
 P S [Root R] [atlas-v3 Root D] ->
 (and (= Root [main [[q S] hole]]) (cc.check P S R D))
 _ _ _ _ -> false)
