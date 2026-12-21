(cc.boot)
(define cc.assert
 Name true -> (output "PASS ~A~%" Name)
 Name _ -> (simple-error (make-string "FAIL ~A" Name)))
(define cc.fixture
 Name S -> (cc.assert Name (cc.files (cc.read (cn Name ".core")) S
   (cc.read (cn Name ".ir")) (cc.read (cn Name ".proof")))))
(cc.fixture "free" true)
(cc.fixture "dead" true)
(cc.fixture "split" false)
(cc.fixture "pool" false)
(cc.fixture "twins" false)
(define cc.exercise
 P [Root [[K V Y] | Rs]] [atlas-v3 Root [C | Ds]] ->
 (let R [[K V Y] | Rs] D [C | Ds] Ws (cc.tape false R)
  (do (cc.assert explicit (cc.verify P false R D Ws))
      (cc.assert reordered (cc.verify P false (reverse R) (reverse D) (reverse Ws)))
      (cc.assert wrong-static (not (cc.check P true R D)))
      (cc.assert wrong-header (not (cc.files P false [Root R] [atlas-v3 bad D])))
      (cc.assert missing-target (not (cc.verify P false Rs Ds (tl Ws))))
      (cc.assert duplicate (not (cc.verify P false [(hd R) | R] [C | D] [(hd Ws) | Ws])))
      (cc.assert proof (not (cc.verify P false R [bad | Ds] Ws)))
      (cc.assert formals (not (cc.verify P false [[K [] Y] | Rs] D Ws)))
      (cc.assert origin (not (cc.verify P false [[K V [closure [q [shared [mk]]] y [+ y [q 1]]]] | Rs] D Ws)))
      (cc.assert bad-history (not (cc.verify P false R D [[K [[unknown []]]] | (tl Ws)])))
      (cc.assert truncated (not (cc.verify P false R Ds Ws)))
      (cc.assert malformed (not (cc.check P false [bad] D)))
      (cc.assert no-entry (not (cc.verify P false [] [] [])))
      true)))
(cc.exercise (cc.read "split.core") (cc.read "split.ir") (cc.read "split.proof"))
(define cc.extra
 P [Root R] [atlas-v3 Root D] [K V Y C] ->
 (let Rs [[K V Y] | R] Ds [C | D] Ws [[K []] | (cc.tape false R)]
   (do (cc.assert disconnected-explicit (cc.verify P false Rs Ds Ws))
       (cc.assert disconnected-auto (not (cc.check P false Rs Ds))))))
(let P (cc.read "split.core") K [mk [[q 3] hole]]
 (cc.extra P (cc.read "split.ir") (cc.read "split.proof") (cc.select P K [K])))
(output "PASS CHECKER~%")
