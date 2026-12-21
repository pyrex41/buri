\\ The projected pair carries a view across an effectful call.
(set n.*serial* 100000)
(let Code (alloc.source [[main [s x] [call relay [cons [cons s x] x] x]]
                         [relay [a x] [call pick [cons [hd a] [perform x]] [hd [q [40]]]]]
                         [pick [y unused] [hd [hd y]]]])
     _ (write-to-file "out/projected.core" (make-string "~R~%" Code))
     _ (alloc.build (nova.gen Code) projected.comp "projected-compiler" false)
     Artifact (projected.comp 40)
     _ (if (= Artifact (nova.sc Code 40)) pass (simple-error "projected projection mismatch"))
  (alloc.build Artifact projected.dst "projected" false))
(set projected.*events* [])
(define projected.log X -> (do (set projected.*events* [X | (value projected.*events*)]) 0))
(let A (nova.handle (fn projected.log) (freeze (projected.dst alpha)))
     B (nova.handle (fn projected.log) (freeze (projected.dst beta)))
 (if (= [A B (value projected.*events*)] [40 40 [beta alpha]])
    (output "PASS projected pair, pruned argument and ordered effects~%")
    (simple-error "projected regression")))
