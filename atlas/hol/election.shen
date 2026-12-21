(set example.*trace* [])
(define example.log X -> (do (set example.*trace* [X | (value example.*trace*)]) 0))
(output "ELECTION ~R~%" (nova.handle (fn example.log) (freeze (sys.member1 [[0 0 0 0 0 [] 0] [0 0] [0]]))))
(output "EFFECTS ~R~%" (reverse (value example.*trace*)))
