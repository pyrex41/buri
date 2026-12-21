(eval-kl [defun t.run1913 [n p] [if [= n 0] [hd p] [t.run1913 [- n 1] [cons [hd p] [+ [tl p] 1]]]]])
(eval-kl [defun t.run1914 [n p] [if [= n 0] 7 [t.run1913 [- n 1] [cons 7 [+ [tl p] 1]]]]])
(eval-kl [defun t.run1915 [n] [if [= n 0] 7 [t.run1914 [- n 1] [cons 7 1]]]])
(eval-kl [defun t.run [n] [t.run1915 n]])
