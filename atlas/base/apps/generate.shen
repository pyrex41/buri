(define generate.main
  -> (do (set *maximum-print-sequence-size* 1000000)
         (write-to-file "out/ledger-compiler-data.shen"
           (make-string "(define ledger.compiler-data -> ~S)~%" (nova.gen (ledger.language))))))
