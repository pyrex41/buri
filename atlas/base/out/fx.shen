(eval-kl [defun fx.generated2220 [f x] [nova.invoke f x]])
(eval-kl [defun fx.generated2221 [captured] [nova.invoke [lambda scale [lambda x [do scale [if [< x 0] 0 [do [nova.perform [cons seen [cons captured []]]] [nova.perform [cons emit [cons [+ captured [* scale x]] []]]]]]]]] 3]])
(eval-kl [defun fx.generated [input] [nova.invoke [lambda f [nova.invoke [lambda f [lambda arg [fx.generated2220 f arg]]] f]] [fx.generated2221 input]]])
