(eval-kl [defun clo.run1979 [] [cons [nova.invoke [lambda n [lambda y [nova.invoke [lambda y [lambda z [do [nova.perform y] [cons y [cons [+ n z] []]]]]] y]]] 7] []]])
(eval-kl [defun clo.run1980 [f x] [nova.invoke [nova.invoke f x] 3]])
(eval-kl [defun clo.run [x] [clo.run1980 [hd [clo.run1979]] x]])
