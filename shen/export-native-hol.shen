\\ Decode only literal transcript data. Never evaluate captured forms.
(tc -)
(define buri.schema-literal
  [] -> []
  [cons X Xs] -> [(buri.schema-literal X) | (buri.schema-literal Xs)]
  X -> X where (or (symbol? X) (number? X))
  _ -> (simple-error "Nonliteral schema input"))
(define buri.native-hol-schema
  [schema Name inputs Scope source Source emitted Target] N Stream ->
    (pr (cn "native_schema_" (cn (str N)
         (cn "
!rho. keval rho " (cn (buri.native-coq "K" Source Scope)
           (cn " = seval rho " (cn (buri.native-coq "S" Target Scope) "
")))))) Stream))
(define buri.native-hol-schemas [] _ _ -> done
  [Schema | Schemas] N Out ->
    (do (buri.native-hol-schema (buri.schema-literal Schema) N Out)
        (buri.native-hol-schemas Schemas (+ N 1) Out)))
(define buri.export-native-hol Path Log ->
  (let Out (open Path out)
    (do (buri.native-hol-schemas (read-file Log) 0 Out) (close Out))))
