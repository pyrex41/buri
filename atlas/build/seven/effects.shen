\\ A handler lives in one isolate. Restore the outer binding on every exit.
(set nova.*handler* (/. R (simple-error "unhandled operation")))
(define nova.perform
  R -> (let H (value nova.*handler*) (H R)))
(define nova.handle
  H Action -> (let Old (value nova.*handler*)
                   _ (set nova.*handler* H)
                   Result (trap-error (thaw Action)
                             (/. E (do (set nova.*handler* Old) (simple-error (error-to-string E)))))
               (do (set nova.*handler* Old) Result)))

\\ Keep indirect calls indirect even when F specializes to a symbol.
(define nova.invoke F X -> (F X))
