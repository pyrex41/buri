\\ A4 connects the serialized IR rows and certificate rows to the functions
\\ parsed from the emitted KLambda file. atlas.file parses data only; none of
\\ these forms are evaluated or installed.
(define atlas.a4-names
  [] -> []
  [[Name _ _] | Rows] -> [Name | (atlas.a4-names Rows)])

(define atlas.a4-def-names
  [] -> []
  [[defun Name _ _] | Defs] -> [Name | (atlas.a4-def-names Defs)])

(define atlas.a4-unique
  [] -> true
  [X | Xs] -> (and (not (element? X Xs)) (atlas.a4-unique Xs)))

(define atlas.a4-last
  [X] -> X
  [_ | Xs] -> (atlas.a4-last Xs))

(define atlas.a4-calls
  [H | T] Names ->
    (append (if (element? H Names) [H] (atlas.a4-calls H Names))
            (atlas.a4-arguments T Names))
  _ _ -> [])

(define atlas.a4-arguments
  [] _ -> []
  [H | T] Names ->
    (append (atlas.a4-calls H Names) (atlas.a4-arguments T Names)))

(define atlas.a4-rows
  [] [] [] _ -> true
  [[Key Vars _] | IRs] [[Name Key Edges] | Certs]
  [[defun Name Args Body] | Defs] Names ->
    (and (= Vars Args)
         (and (= Edges (atlas.a4-calls Body Names))
              (atlas.a4-rows IRs Certs Defs Names)))
  _ _ _ _ -> false)

(define atlas.a4-check
  Dir -> (atlas.a4-data (atlas.file (cn Dir "/program.ir"))
                        (atlas.file (cn Dir "/program.cert"))
                        (atlas.file (cn Dir "/program.kl")))
  _ -> false)

(define atlas.a4-data
  [[Entry IRs]] [[atlas-v1 atlas.main Certs]] Defs ->
    (if (= Entry (hd (atlas.a4-last IRs)))
        (if (atlas.a4-root Entry Certs)
            (if (and (atlas.a4-unique (atlas.a4-names Certs))
                     (atlas.a4-unique (atlas.a4-keys Certs)))
                (if (= (atlas.a4-names Certs) (atlas.a4-def-names Defs))
                    (atlas.a4-rows IRs Certs Defs (atlas.a4-names Certs))
                    false)
                false)
            false)
        false)
  _ _ _ -> false)

(define atlas.a4-keys
  [] -> []
  [[_ Key _] | Rows] -> [Key | (atlas.a4-keys Rows)])

(define atlas.a4-root
  [main [[q S] hole]] [[atlas.main [main [[q S] hole]] _] | _] -> true
  Entry [_ | Certs] -> (atlas.a4-root Entry Certs)
  _ _ -> false)

(define atlas.a4-proof
  [[Ds Static]] [Core] [[Entry Rows]] [[atlas-v3 Entry Proofs]] [Tape] ->
    (and (= Core (alloc.source Ds))
         (= Entry [main [[q Static] hole]])
         (cc.verify Core Static Rows Proofs Tape))
  _ _ _ _ _ -> false)

(define atlas.a4-replay
  Dir ->
    (let _ (set n.*serial* 30000)
         _ (alloc.boot)
         _ (cc.boot)
       (atlas.a4-proof (atlas.file (cn Dir "/input.atlas"))
                       (atlas.file (cn Dir "/program.core"))
                       (atlas.file (cn Dir "/program.ir"))
                       (atlas.file (cn Dir "/program.proof"))
                       (atlas.file (cn Dir "/program.tape")))))

(define atlas.a4-assert
  Dir ->
    (if (trap-error (and (atlas.a4-check Dir) (atlas.a4-replay Dir)) (/. Err false))
        (output "ATLAS_A4_OK~%")
        (simple-error "Atlas A4 correspondence rejected")))
