(define cert.edges
  [q _] -> []
  [view _ Base] -> (cert.edges Base)
  [edge Key Args _] -> [(n.get Key (value n.*names*)) | (cert.many Args)]
  [_ | Xs] -> (cert.many Xs)
  _ -> [])
(define cert.many
  [] -> []
  [X | Xs] -> (append (cert.edges X) (cert.many Xs)))
(define cert.row
  [Key _ Body] -> [(n.get Key (value n.*names*)) Key (cert.edges Body)])
(define cert.build
  [Entry Defs Proofs] Name Stem Require ->
    (do (write-to-file (cn "out/" (cn Stem ".proof")) (make-string "~R~%" [atlas-v2 Entry Proofs]))
        (cert.export [Entry Defs] Name Stem Require)) where (= (length Defs) (length Proofs))
  [_ _ _] _ _ _ -> (simple-error "missing derivation")
  _ _ _ _ -> (simple-error "driver did not issue a certificate"))
(define cert.export
  Artifact Name Stem Require ->
    (do (write-to-file (cn "out/" (cn Stem ".ir")) (make-string "~R~%" Artifact))
    (let N (stage.build Artifact Name Stem Require)
         Path (cn "out/" (cn Stem ".cert"))
         Rows (map (fn cert.row) (hd (tl Artifact)))
         _ (write-to-file Path (make-string "~R~%" [atlas-v1 Name Rows]))
      N)))
