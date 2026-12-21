(eval-kl [defun quote.run1724 [bands rate units] [if [= bands []] [* rate units] [if [< units [hd [hd bands]]] [* units [hd [tl [hd bands]]]] [+ [* [hd [hd bands]] [hd [tl [hd bands]]]] [quote.run1724 [tl bands] rate [- units [hd [hd bands]]]]]]]])
(eval-kl [defun quote.run1725 [units] [if [< units 900] [* units 4] [+ 3600 [quote.run1724 [cons [cons 9000 [cons 2 []]] []] 1 [- units 900]]]]])
(eval-kl [defun quote.run1726 [units] [if [< units 100] [* units 0] [+ 0 [quote.run1725 [- units 100]]]]])
(eval-kl [defun quote.run [units] [cons 1900 [cons [quote.run1726 units] []]]])
