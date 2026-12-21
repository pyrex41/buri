(eval-kl [defun recur.dst41002 [n] [if [= n 0] [let nova.slot0 0 [lambda k [do nova.slot0 [let nova.slot1 0 [lambda y [do nova.slot1 [- [+ 40 k] y]]]]]]] [recur.dst41003 [- n 1]]]])
(eval-kl [defun recur.dst41003 [n] [if [= n 0] [let nova.slot0 0 [lambda k [do nova.slot0 [let nova.slot1 0 [lambda y [do nova.slot1 [+ 40 [+ k y]]]]]]]] [recur.dst41002 [- n 1]]]])
(eval-kl [defun recur.dst [x] [recur.dst41003 x]])
