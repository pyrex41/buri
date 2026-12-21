(define time.example ->
 (n.source [[main [s x] [then [apply [lambda z s] x] [lambda y x]]]]))
(write-to-file "out/retime.core" (make-string "~R~%" (time.example)))
(cert.build (nova.sc (time.example) 7) timed.dst "retime" false)
(define time.case ->
 [[main [s x] [if s [lambda y y] [lambda z z]]]])
(write-to-file "out/renumber.core" (make-string "~R~%" (time.case)))
(cert.build (nova.sc (time.case) false) renumber.dst "renumber" false)
(define time.deep ->
 [[main [s x] [lambda y [if s [apply x y] [q 0]]]]])
(write-to-file "out/depth.core" (make-string "~R~%" (time.deep)))
(cert.build (nova.sc (time.deep) true) depth.dst "depth" false)
(cert.build (nova.gen (time.deep)) depth.comp "depth-compiler" false)
(if (= (depth.comp true) (nova.sc (time.deep) true))
    (output "MATCH direct and generated compiler~%")
    (simple-error "projection mismatch"))
(if (and (= (nova.invoke (timed.dst 11) 4) 11)
       (and (= (nova.invoke (renumber.dst 11) 42) 42)
            (= (nova.invoke (depth.dst (/. X (+ 1 X))) 10) 11)))
    (output "REENTRY PASS~%")
    (simple-error "escape mismatch"))

\\ The discarded operator and the returned closure both have two free
\\ variables. A second call must allocate independently after driving.
(define time.two ->
 (n.source [[main [s x]
    [then [apply [lambda u [+ s x]] x]
          [lambda z [if [= z [q 0]] x [+ s z]]]]]]))
(n.link (nova.sc (time.two) 7) multi.dst "out/multi")
(let A (multi.dst 11) B (multi.dst 11)
  (if (and (not (= A B)) (and (= (nova.invoke A 0) 11) (= (nova.invoke B 4) 11)))
      (output "MULTI CAPTURE PASS~%")
      (simple-error "multi-slot capture mismatch")))
