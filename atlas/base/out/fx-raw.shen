(eval-kl [defun fx.raw [policy input] [nova.invoke [lambda f [nova.invoke [lambda f [lambda arg [fx.raw1977 f arg]]] f]] [fx.raw1976 policy input]]])
(eval-kl [defun fx.raw1976 [scale captured] [nova.invoke [lambda scale [lambda x [do scale [if [< x 0] 0 [do [nova.perform [cons seen [cons captured []]]] [nova.perform [cons emit [cons [+ captured [* scale x]] []]]]]]]]] scale]])
(eval-kl [defun fx.raw1977 [f x] [nova.invoke f x]])
