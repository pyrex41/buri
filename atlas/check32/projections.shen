(define cc.artifact
 Name P S [Entry R D] ->
 (do (cc.assert Name (cc.files P S [Entry R] [atlas-v3 Entry D]))
     (output "ROWS ~A ~A~%" Name (length R))))
(set n.*serial* 30000)
(alloc.boot)
(cc.artifact f3 (alloc.online) (alloc.online) (nova.sc (alloc.online) (alloc.online)))
(cc.artifact f2 (alloc.online) (cc.read "split.core") (nova.gen (cc.read "split.core")))
(cc.artifact f1 (cc.read "split.core") false (split.comp false))
(output "PASS PROJECTIONS~%")
