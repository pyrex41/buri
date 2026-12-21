(eval-kl [defun t.safe1918 [bad] 13])
(eval-kl [defun t.safe [x] [if [= x 0] 8 [t.safe1918 [hd []]]]])
