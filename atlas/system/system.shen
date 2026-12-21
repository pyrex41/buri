\\ A system takes a static profile and dynamic [state marks event].
\\ [] requests the link plan. Marks are indexed by static peer order.
\\ During elections they record votes, during leadership match indices.
(define sys.core
 -> [[main [cfg frame]
      [if [= frame [q []]]
        [call plan [hd cfg] [b cfg] [c cfg] [e cfg] [fifth cfg]]
        [call route-system [hd cfg] [b cfg] [c cfg] [hd frame] [b frame] [c frame]]]]
     [plan [id peers needed opts deploy]
      [ls id peers needed
       [if [= [hd opts] [q delta]] [q suffix] [q full]]
       [if [= [b opts] [q wal]] [q journal] [q replace]]
       [if [= [c opts] [q binary]] [q etf] [q json]]
       [if [= [e opts] [q pooled]] [q stream] [q oneshot]]
       deploy]]
     [route-system [id peers needed s marks m]
      [if [= [hd m] [q 8]]
       [call lookup [c m] [call drop [- [size s] [b m]] [log s]]]
       [if [all [any [= [hd m] [q 3]] [= [hd m] [q 5]]] [= [term s] [b m]]]
        [if [all [= [hd m] [q 3]] [= [role s] [q 1]]]
          [call tally id needed s [call mark peers marks [c m] [q 1]] m]
          [if [all [= [hd m] [q 5]] [= [role s] [q 2]]]
           [call tally id needed s [call mark peers marks [c m] [e m]] m]
           [ls s marks]]]
        [call track s [call dispatch id s m] marks]]]]
     [mark [peers marks src idx]
       [if [= peers [q []]] [q []]
        [cons [if [all [= src [hd peers]] [< [hd marks] idx]] idx [hd marks]]
              [call mark [tl peers] [tl marks] src idx]]]]
     [zeros [xs] [if [cons? xs] [cons [q 0] [call zeros [tl xs]]] [q []]]]
     [track [old ns marks]
       [ls ns [if [all [= [term old] [term ns]] [= [role old] [role ns]]]
                marks [call zeros marks]]]]
     [tally [id needed s marks m]
      [let k [if [= needed [q 1]]
              [if [< [hd marks] [b marks]] [b marks] [hd marks]]
              [hd [call drop [- needed [q 1]] [call descending marks]]]]
       [if [= k [q 0]] [ls s marks]
        [call track s
          [if [= [hd m] [q 3]] [call dispatch id s m]
           [call advance s k]] marks]]]]
     [descending [xs]
       [if [cons? xs] [call insert [hd xs] [call descending [tl xs]]] [q []]]]
     [insert [v xs]
       [if [cons? xs]
        [if [< v [hd xs]] [cons [hd xs] [call insert v [tl xs]]] [cons v xs]]
        [ls v]]]])

(define sys.language
  -> (n.source (map (fn r.def)
        (append (sys.core) (append (tl (r.common)) (append (r.elections) (r.replication)))))))
