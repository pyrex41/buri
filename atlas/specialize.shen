\\ Use the trusted Atlas driver and checker. Never install user rows.
(define atlas.write
 File X -> (write-to-file File (make-string "~R~%" X)))

(define atlas.emit
 P S [Entry Rows Proofs] ->
 (let Tape (cc.tape S Rows)
      _ (if (and (= Entry [main [[q S] hole]]) (cc.verify P S Rows Proofs Tape))
            true (simple-error "Atlas certificate rejected"))
      Defs (map (fn alloc.row) Rows)
      _ (set n.*serial* 1)
      _ (set n.*entry* Entry)
      _ (set n.*prefix* atlas.main)
      _ (set n.*names* (map (fn n.name) Defs))
      Code (map (fn n.kl) Defs)
      _ (atlas.write "program.core" P)
      _ (atlas.write "program.ir" [Entry Rows])
      _ (atlas.write "program.proof" [atlas-v3 Entry Proofs])
      _ (atlas.write "program.tape" Tape)
      _ (atlas.write "program.cert" [atlas-v1 atlas.main (map (fn cert.row) Defs)])
      _ (write-to-file "program.kl" (n.lines Code "~R~%"))
      _ (write-to-file "program.shen" (n.lines Code "(eval-kl ~S)~%"))
   (output "ATLAS_CHECKED_ROWS ~A~%" (length Rows))))

(define atlas.specialize
 [[Ds Static]] ->
 (let Core (alloc.source Ds)
      _ (set n.*serial* 30000)
      _ (alloc.boot)
      _ (cc.boot)
   (atlas.emit Core Static (nova.sc Core Static)))
 _ -> (simple-error "expected one (definitions static-input) form"))

(atlas.specialize (atlas.file "input.atlas"))
