(eval-kl [defun loop.run2283 [f xs] [if [cons? xs] [cons [nova.invoke f [hd xs]] [loop.run2283 f [tl xs]]] []]])
(eval-kl [defun loop.run [xs] [loop.run2283 [nova.invoke [lambda bias [lambda x [do [nova.perform x] [+ x bias]]]] 7] xs]])
