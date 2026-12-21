(define alloc.system
 -> (alloc.source (map (fn r.def)
        (append (sys.core) (append (tl (r.common)) (append (r.elections) (r.replication)))))))
(set n.*serial* 1644)
(write-to-file "out/system.core" (make-string "~R~%" (alloc.system)))
(alloc.build (nova.gen (alloc.system)) sys.compiler "system-compiler" true)
