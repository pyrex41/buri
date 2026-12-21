(set n.*serial* 20000)
(n.boot)
(define demo.build
  Code Static Compiler Target File ->
   (let _ (write-to-file (cn "out/" (cn File ".core")) (make-string "~R~%" Code))
        _ (cert.build (nova.gen Code) Compiler (cn File "-compiler") false)
        Artifact (eval-kl [Compiler Static])
        _ (if (= Artifact (nova.sc Code Static)) pass (simple-error "self-application differs"))
     (cert.build Artifact Target File false)))
(set n.*serial* 2500)
(demo.build [[main [s x] [if s [lambda y y] [lambda z z]]]]
 false site.comp site.dst "site")
(demo.build [[main [s x] [lambda y [if s [apply x y] [q 0]]]]]
 true depth.comp depth.dst "depth")
(demo.build [[main [s x] [cons [call mk [q 1] x] [call mk [q 2] x]]]
             [mk [a x] [lambda y [+ y x]]]]
 false split.comp split.dst "split")
(let Pair (split.dst 40)
 (if (and (= (nova.invoke (site.dst 0) 7) 7)
      (and (= (nova.invoke (depth.dst (/. V (+ V 1))) 5) 6)
       (and (not (= (hd Pair) (tl Pair)))
        (and (= (nova.invoke (hd Pair) 2) 42) (= (nova.invoke (tl Pair) 3) 43)))))
  (output "PASS escaping closures, allocation identity, F2 = direct including proofs~%")
  (simple-error "closure semantics")))
