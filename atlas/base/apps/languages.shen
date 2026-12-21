\\ Gate policies are [minimum sample count, max error basis points,
\\ slow threshold in milliseconds, max slow basis points].
\\ The rows are pairs of HTTP status and integer duration.
(define gate.language
  -> (n.source
      [[main [policy rows]
        [call scan policy rows [q 0] [q 0] [q 0] [q 0]]]
       [scan [policy rows total errors slow peak]
        [if [= rows [q []]]
         [ls [if [< total [hd policy]] [q insufficient]
              [if [< [* [b policy] total] [* errors [q 10000]]] [q errors-over-budget]
               [if [< [* [e policy] total] [* slow [q 10000]]] [q latency-over-budget]
                [q pass]]]]
             total errors slow peak]
         [call scan policy [tl rows] [+ total [q 1]]
          [if [< [hd [hd rows]] [q 500]] errors [+ errors [q 1]]]
          [if [< [c policy] [b [hd rows]]] [+ slow [q 1]] slow]
          [if [< peak [b [hd rows]]] [b [hd rows]] peak]]]]]))

\\ Tariff = [base cents, list of [width, cents per unit], overflow rate].
(define quote.language
  -> (n.source
      [[main [plan units]
        [ls [hd plan] [call charge [b plan] [c plan] units]]]
       [charge [bands rate units]
        [if [= bands [q []]] [* rate units]
         [if [< units [hd [hd bands]]]
          [* units [b [hd bands]]]
          [+ [* [hd [hd bands]] [b [hd bands]]]
           [call charge [tl bands] rate [- units [hd [hd bands]]]]]]]]]))

\\ An unbounded loop and deliberately growing static stack.
(define stack.language
  -> (n.source
      [[main [item n] [call repeat item n [q []]]]
       [repeat [item n xs]
        [if [= n [q 0]] xs
         [call repeat item [- n [q 1]] [cons item xs]]]]]))
