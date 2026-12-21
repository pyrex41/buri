(eval-kl [defun t.price [plan units] [cons [hd plan] [cons [t.price1756 [hd [tl plan]] [hd [tl [tl plan]]] units] []]]])
(eval-kl [defun t.price1756 [bands rate units] [if [= bands []] [* rate units] [if [< units [hd [hd bands]]] [* units [hd [tl [hd bands]]]] [+ [* [hd [hd bands]] [hd [tl [hd bands]]]] [t.price1756 [tl bands] rate [- units [hd [hd bands]]]]]]]])
