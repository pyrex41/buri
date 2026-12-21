(set n.*serial* 60000)
(alloc.demo [[main [s x] [= s s]]] 40 same.comp same.dst "same")
(alloc.demo [[main [s x] [call f x s]] [f [a b] [cons a b]]] 40 tail.comp tail.dst "tail")
(if (and (same.dst 9) (= (tail.dst 9) [9 | 40]))
    (output "PASS folded equality and trailing static argument~%")
    (simple-error "graph regression"))
(alloc.demo [[main [s x] [call grow s x]]
             [grow [a n] [if [= n [q 0]] [lambda k [+ k a]]
                              [call grow [+ a [q 1]] [- n [q 1]]]]]]
 1 grow.comp grow.dst "grow")
(if (= 14 (nova.invoke (grow.dst 10) 3))
    (output "PASS growing key and escaping closure~%")
    (simple-error "generalized closure"))
