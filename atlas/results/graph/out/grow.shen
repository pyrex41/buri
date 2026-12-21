(eval-kl [defun grow.dst60332 [a n] [if [= n 0] [let nova.slot0 0 [lambda k [do nova.slot0 [+ k a]]]] [grow.dst60332 [+ a 1] [- n 1]]]])
(eval-kl [defun grow.dst60333 [n] [if [= n 0] [let nova.slot0 0 [lambda k [do nova.slot0 [+ k 1]]]] [grow.dst60332 2 [- n 1]]]])
(eval-kl [defun grow.dst [x] [grow.dst60333 x]])
