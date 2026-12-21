(define stage.kind
  hole -> dynamic
  [q _] -> fixed
  [shape A B] -> [pair (stage.kind A) (stage.kind B)])
(define stage.events
  [edge [F Ps] Args Reason] -> [[Reason F (map (fn stage.kind) Ps)]
                               | (stage.events Args)]
  [q _] -> []
  [X | Xs] -> (append (stage.events X) (stage.events Xs))
  _ -> [])

(define stage.trace
  [[Key Params Body] | Ds] -> (append (stage.events Body) (stage.trace Ds))
  [] -> [])

(define stage.build
  Artifact Name Stem Require ->
     (let Events (stage.trace (hd (tl Artifact)))
          File (cn "out/" Stem)
          _ (write-to-file (cn File ".trace") (n.lines Events "~R~%"))
          Tags (map (/. E (hd E)) Events)
          W (sum (map (/. T (if (= T whistle-generalize) 1 0)) Tags))
          F (sum (map (/. T (if (= T fold) 1 0)) Tags))
          _ (if (and Require (or (= W 0) (= F 0))) (error "missing whistle/fold ~S" Name) ok)
          N (n.link Artifact Name File)
       (output "STAGE ~A definitions=~A generalizations=~A folds=~A~%" Name N W F)))

\\ Small example programs hit the all-dynamic frontier before a separate
\\ fold event. Check the actual back edge, including its entire key.
(define stage.self-edge
  Key [q _] -> false
  Key [edge Target Args whistle-generalize] -> (or (= Key Target) (stage.self-edge Key Args))
  Key [A | B] -> (or (stage.self-edge Key A) (stage.self-edge Key B))
  _ _ -> false)
(define stage.cycle
  [] -> false
  [[Key _ Body] | Rest] -> (or (stage.self-edge Key Body) (stage.cycle Rest)))
(define stage.recursive
  Artifact Name Stem ->
   (if (stage.cycle (hd (tl Artifact)))
       (stage.build Artifact Name Stem false)
       (error "missing generalized recursive edge ~S" Name)))
