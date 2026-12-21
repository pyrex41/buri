(set n.*serial* 20000)
(alloc.boot)
(define alloc.demo
  Ds Static Compiler Target File ->
   (let Code (alloc.source Ds)
        _ (write-to-file (cn "out/" (cn File ".core")) (make-string "~R~%" Code))
        _ (alloc.build (nova.gen Code) Compiler (cn File "-compiler") false)
        Artifact (eval-kl [Compiler Static])
        _ (if (= Artifact (nova.sc Code Static)) pass (simple-error "self-application differs"))
     (alloc.build Artifact Target File false)))
(set n.*serial* 40000)
(alloc.demo [[main [s x] [lambda z [lambda y s]]]] true free.comp free.dst "free")
(alloc.demo [[main [s x] [lambda z [lambda y [if [q true] [q true] z]]]]]
 true dead.comp dead.dst "dead")
(alloc.demo [[main [s x] [cons [call mk [q 1] x] [call mk [q 2] x]]]
             [mk [a x] [lambda y [+ y a]]]]
 false split.comp split.dst "split")
(alloc.demo [[main [s x] [cons [call mk [q 1]] [call mk [q 2]]]]
             [mk [a] [lambda y y]]]
 false pool.comp pool.dst "pool")
(alloc.demo [[main [s x] [cons [lambda y y] [lambda y y]]]]
 false twins.comp twins.dst "twins")
(define alloc.twice
 F -> (let A (nova.invoke F 1) B (nova.invoke F 2)
        (and (not (= A B)) (nova.invoke A 0) (nova.invoke B 0))))
(if (and (not (= (free.dst 0) (free.dst 0))) (alloc.twice (free.dst 0)))
    (output "PASS static capture eliminated~%") (simple-error "fresh alias"))
(if (alloc.twice (dead.dst 0))
    (output "PASS dead capture eliminated~%") (simple-error "dead alias"))
(let P (split.dst 0)
 (if (and (not (= (hd P) (tl P))) (= 8 (nova.invoke (hd P) 7)) (= 9 (nova.invoke (tl P) 7)))
    (output "PASS same fresh origin in two keys~%") (simple-error "split alias")))
(let P (pool.dst 0) Q (twins.dst 0)
 (if (and (= (hd P) (tl P)) (not (= (hd Q) (tl Q))) (= (hd Q) (hd (twins.dst 1))))
     (output "PASS shared reuse across keys and distinct identical sites~%")
     (simple-error "shared alias")))

(alloc.demo [[main [s x] [call even s x]]
             [even [s n] [if [= n [q 0]] [lambda k [lambda y [+ s [+ k y]]]]
                            [call odd s [- n [q 1]]]]]
             [odd [s n] [if [= n [q 0]] [lambda k [lambda y [- [+ s k] y]]]
                           [call even s [- n [q 1]]]]]]
 40 recur.comp recur.dst "recur")
(let A (recur.dst 12) B (recur.dst 11) C (nova.invoke A 2)
 (if (and (= 45 (nova.invoke C 3)) (= 39 (nova.invoke (nova.invoke B 2) 3))
          (= 46 (nova.invoke C 4)) (not (= A (recur.dst 12)))
          (not (= C (nova.invoke A 2))))
     (output "PASS mutual recursion and escaped nested closures~%")
     (simple-error "recursive closure regression")))
(alloc.demo [[main [s nova.slot0] [lambda nova.slot1 [lambda z [+ nova.slot0 [+ z nova.slot1]]]]]]
 false collide.comp collide.dst "collide")
(if (= 42 (nova.invoke (nova.invoke (collide.dst 38) 3) 1))
 (output "PASS marker collision and lexical scope~%") (simple-error "marker collision"))
