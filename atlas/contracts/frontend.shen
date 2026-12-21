\\ Run the public frontend and retain both sides of the normalization boundary.
(define fm.source
  Ds -> (let Before (map (fn n.def) Ds)
             After (alloc.source Ds)
          [Before After]))
(define fm.lower
  [Vs E] -> [Vs E (alloc.lower E Vs)])
(let Sources [[[main [s x] [lambda a s]]]
               [[main [s x] [lambda s [lambda s s]]]]
               [[main [s x] [cons [lambda x x] [lambda x [lambda y x]]]]
                [nova.site0 [] [q 1]] [nova.site2 [] [q 2]]]
               [[main [s x] [let x s [lambda s [call x [apply [lambda x x] x]]]]]
                [x [v] [perform v]]]
               [[main [s x] [lambda y [cons [q [lambda y x]] [lambda x y]]]]]]
     Lower [[[nova.slot0 nova.slot1] [closure [q [fresh [main]]] nova.slot2 [q 40]]]
            [[x] [closure [q [fresh [main]]] a [closure [q [fresh [0 main]]] b [cons x a]]]]
            [[x] [closure [q [shared [main]]] x [hd [q [closure x]]]]]
            [[s] [edge [main [hole]] [[view hole [closure [q [fresh [main]]] a s]]] fold]]]
     _ (write-to-file "out/frontend.source" (make-string "~R~%" (map (fn fm.source) Sources)))
     _ (write-to-file "out/frontend.lower" (make-string "~R~%" (map (fn fm.lower) Lower)))
     _ (if (= (alloc.marker 0 [nova.slot0 nova.slot1 nova.slot0]) nova.slot2) pass (simple-error "marker collision"))
     _ (if (n.captures [x] [lambda x [call x x]]) (simple-error "shadowed name captured") pass)
  (output "PASS Shen frontend classification and lowering~%"))
