(define public.run
  P -> [P (trap-error [ok (alloc.source P)] (/. E [reject]))])
(let Inputs [[[main [s x] [let a s [lambda s [cons a s]]]]]
             [[main [s x] [ls [b x] [c x] [e x] [fifth x] [q [lambda a s]]]]]
             [[main [s x] [lambda a s]]]
             [[main [s x] [closure shared a s]]]
             [[main [s x] [lambda x [lambda x x]]] [nova.site0 [] [q 0]]]
             [[main [s x] [call maker s]] [maker [a] [lambda y [then [perform y] [+ a y]]]]]
             [[main [s x] [call loop s x]] [loop [a b] [if b [call loop a [q false]] a]]]
             [[main [s x] [call ghost x]]]
             [[main [s x] [call main s]]]
             [[main [x x] x]]
             [[main [s x] [lambda a unbound]]]
             [[main [s x] x] [main [a b] a]]
             [[main [s] s]]
             [[main [s x] [q [let s x not-code]]]]]
     _ (write-to-file "out/public.source" (make-string "~R~%" (map (fn public.run) Inputs)))
 (output "PASS public Shen source~%"))
