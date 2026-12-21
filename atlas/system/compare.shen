(define sys.check
  I Members Options Deployment ->
    (let Peers (remove I Members)
         Cfg [I Peers (/ (length Peers) 2) Options Deployment]
      (if (= (sys.compiler Cfg) (nova.sc (sys.language) Cfg)) pass (simple-error "F1 mismatch"))))

(define sys.project
  Members Options Deployment ->
    (do (if (= (nova.gen (sys.language)) (nova.sc (n.online) (sys.language))) pass
            (simple-error "F2 mismatch"))
        (map (/. I (sys.check I Members Options Deployment)) Members)
        (output "PASS direct F1 and F2 agreement~%")))
