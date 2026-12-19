(define-native buri.mask (B)
  (return-word (vmask (v128 B 0))))

(define buri.check-mask
  _ 16 -> (output "BURI_MASK_OK 16~%")
  B K -> (do (shen-jit.u8! B K 128)
             (if (= (buri.mask B) (shen-jit.shift-left 1 K))
                 (do (shen-jit.u8! B K 0) (buri.check-mask B (+ 1 K)))
                 (simple-error "wrong lane in mask"))))
(buri.check-mask (shen-jit.bytes 16) 0)
