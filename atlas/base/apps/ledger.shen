\\ A newly supplied language for summing a list under a configurable
\\ transformation. The program is a pipeline of [op operand] instructions.
(define ledger.language
  -> (n.source
    [[main [code items] [call scan code items [q 0] [q 0]]]
     [scan [code items total count]
       [if [= items [q []]] [ls count total]
        [call scan code [tl items] [+ total [call calc code [hd items]]] [+ count [q 1]]]]]
     [calc [code x]
       [if [= code [q []]] x
        [if [= [hd [hd code]] [q add]] [call calc [tl code] [+ x [b [hd code]]]]
         [if [= [hd [hd code]] [q times]] [call calc [tl code] [* x [b [hd code]]]]
          [if [= [hd [hd code]] [q cap]]
           [call calc [tl code] [if [< x [b [hd code]]] x [b [hd code]]]]
           [simple-error [q "unknown instruction"]]]]]]]]))
