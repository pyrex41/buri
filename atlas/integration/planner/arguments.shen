(thorn.defaults)
(kb-> [[all s [matches [exact s] s]]
       [all x [matches wild x]]
       [all p [all q [all a [all b
         [[[matches p a] & [matches q b]] =>
          [matches [product p q] [duo a b]]]]]]]])
(<-kb [all s [all x [matches [product [exact s] [product wild [exact empty]]] [duo s [duo x empty]]]]])
