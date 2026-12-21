(define compile.main
  -> (do (set *maximum-print-sequence-size* 1000000)
         (write-to-file "out/ledger-data.shen"
           (make-string "(define ledger.data -> ~S)~%" (ledger.compiler [[times 2] [add 3] [cap 100]])))))
