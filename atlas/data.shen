\\ Parenthesized Atlas data, without Shen macro expansion or evaluation.
(define atlas.digit? C -> (and (>= C 48) (<= C 57)))
(define atlas.number
 [] N -> N
 [C | Cs] N -> (atlas.number Cs (+ (* N 10) (- C 48)))
   where (and (atlas.digit? C) (< N 100000000))
 _ _ -> (simple-error "invalid or oversized Atlas integer"))
(define atlas.text [] -> "" [C | Cs] -> (cn (n->string C) (atlas.text Cs)))
(define atlas.atom
 [45 C | Cs] -> (- 0 (atlas.number [C | Cs] 0)) where (atlas.digit? C)
 [C | Cs] -> (atlas.number [C | Cs] 0) where (atlas.digit? C)
 Cs -> (intern (atlas.text Cs)))
(define atlas.flush
 [] A -> A
 Word A -> [(atlas.atom (reverse Word)) | A])
(define atlas.read
 [] W A [] -> (reverse (atlas.flush W A))
 [40 | Bs] W A Stack -> (atlas.read Bs [] [] [(atlas.flush W A) | Stack])
 [41 | Bs] W A [B | Stack] -> (atlas.read Bs [] [(reverse (atlas.flush W A)) | B] Stack)
 [C | Bs] W A Stack -> (atlas.read Bs [] (atlas.flush W A) Stack)
   where (element? C [9 10 13 32])
 [C | Bs] W A Stack -> (atlas.read Bs [C | W] A Stack)
   where (or (and (>= C 97) (<= C 122)) (atlas.digit? C) (element? C [42 43 45 46 60 61 63 95]))
 _ _ _ _ -> (simple-error "invalid Atlas data"))
(define atlas.file Path -> (atlas.read (read-file-as-bytelist Path) [] [] []))
