(define sys.member
  I Members Options Deployment ->
    (let Peers (remove I Members)
         Cfg [I Peers (/ (length Peers) 2) Options Deployment]
         Name (intern (cn "sys.member" (str I)))
         IR (sys.compiler Cfg)
         _ (alloc.build IR Name (cn "member" (str I)) false)
         Plan (eval-kl [Name []])
      (write-to-file (cn "out/plan" (str I)) (make-string "~R~%" Plan))))

(define sys.project
  Members [R S C H] Deployment ->
    (do (if (and (element? Members [[1 2 3] [1 2 3 4 5] [1 2 3 4 5 6 7]])
                 (element? R [full delta]) (element? S [snapshot wal])
                 (element? C [json binary]) (element? H [short pooled]))
            pass (simple-error "invalid system profile"))
        (set n.*serial* 1654)
        (map (/. I (sys.member I Members [R S C H] Deployment)) Members)
        (set n.*serial* [])
        (output "PASS member projection~%")))
