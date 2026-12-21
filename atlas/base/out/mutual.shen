(eval-kl [defun t.parity1919 [n] [if [= n 0] odd [t.parity1920 [- n 1]]]])
(eval-kl [defun t.parity1920 [n] [if [= n 0] even [t.parity1919 [- n 1]]]])
(eval-kl [defun t.parity [n] [t.parity1920 n]])
