(define nested.source -> [[main [s x] [lambda z [lambda y [if [q true] [q true] z]]]]])
(boundary.build (n.source (nested.source)) nested.comp nested.dst "nested")
(let F (nested.dst 0)
     A (nova.invoke F 1)
     B (nova.invoke F 2)
 (if (and (not (= A B)) (and (nova.invoke A 0) (nova.invoke B 0)))
  (output "PASS nested captured site inside closed helper~%")
  (simple-error "dead branch collapsed distinct allocations")))

\\ Preserve the pre-fix core as a negative test without running it as a target.
(define nested.unprotected ->
 [[main [s x] [call nova.site0]]
  [nova.site0 [] (n.site-body 16 [lambda z [apply [lambda z [lambda y [if [q true] [q true] z]]] z]])]])
(boundary.build (nested.unprotected) old.comp old.dst "old")

\\ The static reference is dead. The remaining call is indirect.
(define pinned.source ->
 [[main [s x] [lambda y [if [q false] s [apply y [q 7]]]]]])
(boundary.build (n.source (pinned.source)) pinned.comp pinned.dst "pinned")
(let A (pinned.dst 0)
     B (pinned.dst 0)
 (if (and (not (= A B)) (= 8 (nova.invoke A (/. X (+ X 1)))) (= 14 (nova.invoke B (/. X (* X 2)))))
  (output "PASS pinned static slot and indirect clients~%")
  (simple-error "pinned slot disappeared")))
