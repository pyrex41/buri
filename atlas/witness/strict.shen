(define witness.reject
  Value -> (trap-error (do (cert.build Value forbidden "forbidden" false) false) (/. E true)))
(if (and (witness.reject [root []]) (witness.reject [root [[root [] x]] []]))
    (output "PASS missing evidence rejected~%")
    (simple-error "accepted missing evidence"))
