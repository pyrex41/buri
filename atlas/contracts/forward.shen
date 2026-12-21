\\ The first argument's known head passes through a view in relay.
(set n.*serial* 100000)
(let Code (alloc.source [[main [s x] [call relay [cons s x] x]]
                         [relay [a x] [call pick [cons a [perform x]] [hd [q [40]]]]]
                         [pick [y unused] [hd [hd y]]]])
     _ (write-to-file "out/forward.core" (make-string "~R~%" Code))
     _ (alloc.build (nova.gen Code) forward.comp "forward-compiler" false)
     Artifact (forward.comp 40)
     _ (if (= Artifact (nova.sc Code 40)) pass (simple-error "forward projection mismatch"))
  (alloc.build Artifact forward.dst "forward" false))
(set forward.*events* [])
(define forward.log X -> (do (set forward.*events* [X | (value forward.*events*)]) 0))
(let A (nova.handle (fn forward.log) (freeze (forward.dst alpha)))
     B (nova.handle (fn forward.log) (freeze (forward.dst beta)))
 (if (= [A B (value forward.*events*)] [40 40 [beta alpha]])
    (output "PASS forwarded pair, pruned argument and ordered effects~%")
    (simple-error "forward regression")))
