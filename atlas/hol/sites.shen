\\ Fresh and shared closures have opposite equality obligations.
(define site.check
  Name Expected Actual ->
    (if (= Expected Actual) (output "SITE ~A ~A~%" Name Actual)
      (error "site mismatch ~S" Name)))
(site.check shared true (fixed.dst 99))
(n.install (fixed.src) main fixed.orig "hol/build/shared-before")
(site.check shared-source true (fixed.orig 7 0))
(define twins.src -> (n.source
 [[main [s x] [= [call left s] [call right x]]]
  [left [v] [lambda z z]] [right [v] [lambda z z]]
  [nova.site0 [] [q [lambda z z]]]]))
(site.check unique true (n.unique (map (/. D (hd D)) (twins.src))))
(site.check sites 6 (length (twins.src)))
(site.check quoted [q [lambda z z]] (hd (tl (tl (hd (tl (tl (tl (twins.src)))))))))
(cert.build (nova.gen (twins.src)) twins.c "../hol/build/twinsC" false)
(cert.build (twins.c 7) twins.dst "../hol/build/twins" false)
(site.check distinct false (twins.dst 7))
(define fresh.src -> (n.source
 [[main [s x] [= [call make x s] [call make x s]]]
  [make [v flag] [lambda z [if flag v z]]]]))
(cert.build (nova.gen (fresh.src)) fresh.c "../hol/build/freshC" false)
(cert.build (fresh.c false) fresh.dst "../hol/build/fresh" false)
(site.check lost-branch false (fresh.dst 7))
(define nested.src -> (n.source
 [[main [s x] [= [apply [call mk s] x] [apply [call mk x] x]]]
  [mk [v] [lambda z [lambda y y]]]]))
(cert.build (nova.gen (nested.src)) nested.c "../hol/build/nestedC" false)
(cert.build (nested.c 7) nested.dst "../hol/build/nested" false)
(site.check nested true (nested.dst 9))
