(define ct.test
 true -> pass
 false -> (simple-error "contract test"))
(let E [tl [hd [cons [cons [q 3] [q 4]] [perform x]]]]
     C [[x hole]]
     P (ct.prove C E)
     _ (ct.test (ct.check C E [q 4] P))
     _ (ct.test (ct.check C E hole [weaken P]))
     _ (ct.test (not (ct.check C E [q 3] P)))
     _ (ct.test (not (ct.check C [q 4] [q 4] P)))
     _ (ct.test (not (ct.check C x [q 9] [use x [q 9]])))
     _ (ct.test (not (ct.quiet P)))
     _ (ct.test (trap-error (do (ct.close C E [q 4] [f]) false) (/. Ex true)))
     _ (ct.test (trap-error (do (ct.close C [closure fresh z x]
         [closure [q [fresh [other]]] z [q 3]] [f]) false) (/. Ex true)))
 (output "PASS nested product, weakening, forged claims, effect deletion and origin rejection~%"))
(ct.test (trap-error (do (ct.close [[a [q 5]]] [closure fresh a a]
       [closure [q [fresh [f]]] a [q 5]] [f]) false) (/. Ex true)))
(ct.test (trap-error (do (ct.close [[a [q 5]]] [q 5] [q 5] [f]) false) (/. Ex true)))
(output "PASS shadowing and unused capture rejection~%")
(let E [hd [cons [cons [q 3] [q 4]] [perform x]]]
     C [[x hole]]
     K [shape hole [q 4]]
     P (ct.synth C E K)
     _ (ct.test (ct.check C E K P))
     _ (ct.test (not (ct.quiet P)))
     _ (ct.test (= [] (ct.solve C E [shape hole [q 9]])))
     _ (ct.test (= [] (ct.solve [] x hole)))
     _ (ct.test (= [] (ct.solve [[x hole] [x [q 4]]] x [q 4])))
     _ (ct.test (= [] (ct.solve C [hd x] hole)))
 (output "PASS nested weakening, quiet flag, first binding, malformed projection~%"))
(define ct.wide
  0 Ks Vs -> (ct.test (= (ct.restore Ks (ct.retain Ks Vs)) Vs))
  N Ks Vs -> (ct.wide (- N 1) [[q N] hole [shape [q N] hole] | Ks]
                               [N (+ N 1) [N N] | Vs]))
(ct.wide 128 [] [])
(ct.test (= [] (ct.restore [] [])))
(ct.test (= [2 3] (ct.restore [[q 2] [q 3]] [])))
(ct.test (trap-error (do (ct.restore [[shape [q 3] hole]] [[4 5]]) false) (/. Ex true)))
(ct.test (trap-error (do (ct.restore [hole] []) false) (/. Ex true)))
(ct.test (trap-error (do (ct.restore [[q 3]] [3]) false) (/. Ex true)))
(ct.test (trap-error (do (ct.retain [[q 3]] [2]) false) (/. Ex true)))
(output "PASS 384 mixed arguments, empty and static lists, malformed keys and arities~%")
