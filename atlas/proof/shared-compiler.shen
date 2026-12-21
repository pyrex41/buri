(set n.*serial* 1856)
(define fixed.src -> (n.source [[main [s x] [= [call mark [q 1]] [call mark [q 2]]]] [mark [v] [lambda z z]]]))
(cert.build (nova.gen (fixed.src)) fixed.c "../proof/shared/sharedCompiler" false)
