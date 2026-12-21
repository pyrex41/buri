(define ct.demo
  Ds Static Compiler Target File ->
   (let Code (alloc.source Ds)
        _ (write-to-file (cn "out/" (cn File ".core")) (make-string "~R~%" Code))
        _ (alloc.build (nova.gen Code) Compiler (cn File "-compiler") false)
        Artifact (eval-kl [Compiler Static])
        Contract (ct.issue Code Static Artifact)
        _ (write-to-file (cn "out/" (cn File ".ct")) (make-string "~R~%" Contract))
        _ (if (= Artifact (nova.sc Code Static)) pass (simple-error "self-application differs"))
     (alloc.build Artifact Target File false)))
(set n.*serial* 100000)
(ct.demo [[main [s x] [call savefx [cons s [perform x]]]]
             [savefx [a] [lambda z [hd a]]]]
 40 saved.comp saved.dst "saved")
(ct.demo [[main [s x] [call nestfx [cons s [perform x]]]]
             [nestfx [a] [lambda z [lambda y [hd a]]]]]
 40 nested.comp nested.dst "nested")
(set saved.*trace* [])
(define saved.record X -> (do (set saved.*trace* [X | (value saved.*trace*)]) 0))
(let F (nova.handle (fn saved.record) (freeze (saved.dst alpha)))
     G (nova.handle (fn saved.record) (freeze (saved.dst beta)))
     H (nova.handle (fn saved.record) (freeze (nested.dst gamma)))
 (if (and (= [gamma beta alpha] (value saved.*trace*))
          (and (not (= F G))
               (= [40 40 40] [(nova.invoke F 7) (nova.invoke G 8)
                             (nova.invoke (nova.invoke H 9) 10)])))
     (output "PASS escaping shaped captures, fresh identity and effect order~%")
     (simple-error "capture contract failed")))
