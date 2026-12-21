(set *maximum-print-sequence-size* 1000000)
(define n.get
  K [[K V] | _] -> V
  K [_ | Xs] -> (n.get K Xs)
  K [] -> (error "unknown key ~S" K))

(define n.const
  [A | B] -> [cons (n.const A) (n.const B)]
  V -> [intern (str V)] where (and (symbol? V) (element? V (value n.*bound*)))
  V -> V)

(define n.emit
  [slot X B] -> (let Old (value n.*bound*) _ (set n.*bound* [X | Old])
                     Body (n.emit B) _ (set n.*bound* Old) [let X 0 Body])
  [lambda X B] -> (let Old (value n.*bound*) _ (set n.*bound* [X | Old])
                       Body (n.emit B) _ (set n.*bound* Old) [lambda X Body])
  [apply F A] -> [nova.invoke (n.emit F) (n.emit A)]
  [perform R] -> [nova.perform (n.emit R)]
  [then A B] -> [do (n.emit A) (n.emit B)]
  [view _ Base] -> (n.emit Base)
  [q V] -> (n.const V)
  [call F | Xs] -> [(n.get F (value n.*names*)) | (map (fn n.emit) Xs)]
  [edge Key Args _] -> [(n.get Key (value n.*names*)) | (map (fn n.emit) Args)]
  [H | Xs] -> [H | (map (fn n.emit) Xs)]
  X -> X)

(define n.kl
  [Key Vs Body] -> (do (set n.*bound* Vs)
                     [defun (n.get Key (value n.*names*)) Vs (n.emit Body)]))

\\ Reproducible release modules use the numbering in PrintStageTheory.
\\ Ad hoc installs keep separate gensym namespaces.
(set n.*serial* [])
(define n.next-name
  [] -> (gensym (value n.*prefix*))
  I -> (do (set n.*serial* (+ I 1)) (intern (cn (str (value n.*prefix*)) (str I)))))

(define n.name
  [Key _ _] -> [Key (if (= Key (value n.*entry*)) (value n.*prefix*) (n.next-name (value n.*serial*)))])

(define n.lines
  [] _ -> ""
  [X | Xs] Format -> (cn (make-string Format X) (n.lines Xs Format)))

(define n.install
  Defs Entry Name File ->
    (let _ (set n.*entry* Entry)
         _ (set n.*prefix* Name)
         _ (set n.*names* (map (fn n.name) Defs))
         Code (map (fn n.kl) Defs)
         _ (write-to-file (cn File ".kl") (n.lines Code "~R~%"))
         _ (write-to-file (cn File ".shen") (n.lines Code "(eval-kl ~S)~%"))
         _ (map (/. X (eval-kl X)) Code)
      (length Code)))

(define n.link
  [Entry Defs Proofs] Name File ->
    (do (write-to-file (cn File ".proof") (make-string "~R~%" [atlas-v2 Entry Proofs]))
        (n.install Defs Entry Name File)) where (= (length Defs) (length Proofs))
  [Entry Defs] Name File -> (n.install Defs Entry Name File))
