(n.boot)
(define wide.tree
 N 0 -> [call leaf [q N]]
 N D -> [cons (wide.tree (* N 2) (- D 1)) (wide.tree (+ 1 (* N 2)) (- D 1))])
(define wide.run
 P -> (let Count (length (hd (tl (nova.sc P 0))))
         (if (= Count 16385) (output "WIDE ~A~%" Count) (error "wrong size ~A" Count))))
(wide.run (n.source [[main [s x] (wide.tree 1 14)] [leaf [v] v]]))
(define wide.count ->
 (n.source [[main [s x] [call loop s x]]
            [loop [n x] [if [< n [q 1]] x [call loop [- n [q 1]] [+ x [q 1]]]]]]))
(define wide.assert
 A A -> true
 A B -> (error "projection mismatch ~A" false))
(wide.assert (nova.sc (n.online) (wide.count)) (nova.gen (wide.count)))
(cert.build (nova.gen (wide.count)) wide.c "../wideC" false)
(wide.assert (nova.sc (wide.count) 13001) (wide.c 13001))
(cert.build (wide.c 13001) wide.r "../wideR" false)
(wide.assert 13008 (wide.r 7))
(output "RECURSIVE ~A~%" (wide.r 7))
(define folded.source -> (n.source [[main [s x] [if x s [call main s x]]]]))
(define folded.graph
 S -> (let Key [main [[q S] hole]]
        [Key [[Key [x] [if x [q S] [edge Key [x] fold]]]] [[if lookup lookup [dispatch lookup lookup]]]]))
(wide.assert (nova.sc (n.online) (folded.source)) (nova.gen (folded.source)))
(cert.build (nova.gen (folded.source)) folded.c "../foldedC" false)
(wide.assert (folded.graph [nested [q 42]]) (nova.sc (folded.source) [nested [q 42]]))
(wide.assert (folded.graph [nested [q 42]]) (folded.c [nested [q 42]]))
(cert.build (folded.c [nested [q 42]]) folded.r "../foldedR" false)
(wide.assert [nested [q 42]] (folded.r true))
(output "FOLDED exact~%")
