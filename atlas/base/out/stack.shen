(eval-kl [defun stack.run1727 [item n xs] [if [= n 0] xs [stack.run1727 item [- n 1] [cons item xs]]]])
(eval-kl [defun stack.run1728 [n xs] [if [= n 0] xs [stack.run1727 token [- n 1] [cons token xs]]]])
(eval-kl [defun stack.run1729 [n] [if [= n 0] [] [stack.run1728 [- n 1] [cons token []]]]])
(eval-kl [defun stack.run [n] [stack.run1729 n]])
