(set n.*serial* 90000)
(alloc.demo [[main [s x] [call pickfx [cons s [perform x]]]]
             [pickfx [a] [hd a]]]
 40 shape.comp shape.dst "shape")
(set shape.*seen* [])
(define shape.record X -> (do (set shape.*seen* [X | (value shape.*seen*)]) 0))
(let R (nova.handle (fn shape.record) (freeze (shape.dst ping)))
 (if (and (= R 40) (= (value shape.*seen*) [ping]))
     (output "PASS head projection preserves the tail effect~%")
     (simple-error "bad shape or effect")))
