(eval-kl [defun t.down1916 [n v] [if [= n 0] v [t.down1916 [- n 1] [- v 1]]]])
(eval-kl [defun t.down1917 [n] [if [= n 0] -1 [t.down1916 [- n 1] -2]]])
(eval-kl [defun t.down [n] [t.down1917 n]])
