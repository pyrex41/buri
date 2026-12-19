(tc -)
(define buri.hol-name
  zero -> "0" succ -> "SUC" lit -> "Lit" add -> "Add" mul -> "Mul"
  nil -> "[]" cons -> "CONS" halt -> "Halt" push -> "Push"
  plus -> "Plus" times -> "Times" ok -> "Ok" fault -> "Fault"
  nadd -> "nadd" nmul -> "nmul" eval -> "eval" compile -> "compile" run -> "run"
  _ -> (simple-error "Unsupported HOL4 symbol"))
(define buri.hol-sort nat -> "num" expr -> "expr" code -> "code" stack -> "num list" outcome -> "outcome"
  _ -> (simple-error "Unsupported HOL4 sort"))
(define buri.hol-term [v X] -> (cn "v_" (str X))
  [F] -> (buri.hol-name F)
  [F | As] -> (cn "(" (cn (buri.hol-name F) (cn (buri.hol-args As) ")"))))
(define buri.hol-args [] -> ""
  [A | As] -> (cn " " (cn (buri.hol-term A) (buri.hol-args As))))
(define buri.hol-vars [] -> ""
  [[X S] | Vs] -> (cn " (" (cn "v_" (cn (str X) (cn " : " (cn (buri.hol-sort S) (cn ")" (buri.hol-vars Vs))))))))
(define buri.hol-statement Vars L R ->
  (cn (if (= Vars []) "" (cn "!" (cn (buri.hol-vars Vars) ". ")))
      (cn (buri.hol-term L) (cn " = " (buri.hol-term R)))))
(define buri.hol-rules
  [] _ -> ""
  [[_ Vs L R] | Rs] N ->
    (cn "equation_" (cn (str N) (cn "
" (cn (buri.hol-statement Vs L R) (cn "
" (buri.hol-rules Rs (+ N 1))))))))
(define buri.hol-claim
  [theorem Name Vs L R _] ->
    (cn (buri.hol-label Name) (cn "
" (cn (buri.hol-statement Vs L R) "
"))))
(define buri.hol-label
  compiler-continuation -> "exported_compiler_continuation"
  compiler-result -> "exported_compiler_result"
  _ -> (simple-error "Unsupported HOL4 claim"))
(define buri.export-hol Path ->
  (let Text (cn (buri.hol-rules (buri.rules) 0)
                (cn (buri.hol-claim (buri.compiler-theorem))
                    (buri.hol-claim (buri.halt-theorem))))
       Stream (open Path out)
    (do (pr Text Stream) (close Stream))))
