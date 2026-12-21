\\ An escaping closure stored in a list returns a second closure.
(define clo.source
  -> (n.source
      [[main [bias x] [call use [hd [call pack bias]] x]]
       [pack [n] [ls [lambda y [lambda z [then [perform y] [ls y [+ n z]]]]]]]
       [use [f x] [apply [apply f x] [q 3]]]]))
(write-to-file "out/closure.core" (make-string "~R~%" (clo.source)))
(set n.*serial* 1785)
(cert.build (nova.gen (clo.source)) clo.compiler "closure-compiler" false)
(cert.build (clo.compiler 7) clo.run "closure" false)
(set n.*serial* [])
(define clo.record V -> (do (set clo.*log* [V | (value clo.*log*)]) 0))
(define clo.test X ->
  (let _ (set clo.*log* [])
       Y (nova.handle (fn clo.record) (freeze (clo.run X)))
    (if (and (= Y [X 10]) (= (value clo.*log*) [X]))
        (output "CLOSURE ~A ~R~%" X Y)
        (simple-error "closure or effect mismatch"))))
(map (fn clo.test) [-11 0 2 100])

\\ Same call site matters. A literal-only body can turn a fresh closure
\\ into a shared closed lambda when its final capture is specialized.
(define id.raw -> [[main [a b] [call make a]] [make [a] [lambda x [+ x a]]]])
(define id.source -> (n.source (id.raw)))
(write-to-file "out/identity.core" (make-string "~R~%" (id.source)))
(set n.*serial* 1986)
(cert.build (nova.gen (id.source)) id.compiler "identity-compiler" false)
(cert.build (id.compiler 7) id.run "identity" false)
(set n.*serial* [])
(n.install (id.raw) main id.orig "out/identity-source")
(define id.compare [A B] -> (= A B))
(define id.assert A B ->
  (if (and (= A false) (= B false)) (output "IDENTITY fresh~%")
      (simple-error "lost closure identity")))
(id.assert (id.compare (map (/. X (id.orig 7 X)) [2 2]))
           (id.compare (map (/. X (id.run X)) [2 2])))

\\ A recursive fold carries a captured callback across back edges.
(define loop.source ->
  (n.source
    [[main [bias xs] [call walk [lambda x [then [perform x] [+ x bias]]] xs]]
     [walk [f xs] [if [cons? xs]
       [cons [apply f [hd xs]] [call walk f [tl xs]]]
       [q []]]]]))
(write-to-file "out/recursive.core" (make-string "~R~%" (loop.source)))
(set n.*serial* 2099)
(cert.build (nova.gen (loop.source)) loop.compiler "recursive-compiler" false)
(cert.build (loop.compiler 7) loop.run "recursive" false)
(set n.*serial* [])
(set clo.*log* [])
(if (and (= (nova.handle (fn clo.record) (freeze (loop.run [2 5 8]))) [9 12 15])
         (= (value clo.*log*) [8 5 2]))
    (output "RECURSIVE callback pass~%")
    (simple-error "recursive callback mismatch"))
