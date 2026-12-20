open HolKernel Parse boolLib bossLib arithmeticTheory stringTheory listTheory;
val _ = new_theory "buriPrims2Sources";
Definition stock_intern_span_def:
 stock_intern_span = ((("ports/upstream/primitives.scm", "92b8875a276848b473c59879f075f429ba44a7a0"), 350), 640)
End
val literal = stringSyntax.fromMLstring "(define (kl:intern name)\n  (cond ((equal? name \"true\") #t)\n        ((equal? name \"false\") #f)\n        (else (or (and (> (string-length name) 1)\n                      (char-numeric? (string-ref name 0))\n                      (string->number name))\n                  (string->symbol name)))))\n";
val stock_intern_source_def = Define `stock_intern_source = ^literal`;
Definition patched_intern_span_def:
 patched_intern_span = ((("patched:shen-scheme/primitives.scm", "526a89b2d7693e11f50b4726efbd2ed8f111d1fe"), 350), 482)
End
val literal = stringSyntax.fromMLstring "(define (kl:intern name)\n  (cond ((equal? name \"true\") #t)\n        ((equal? name \"false\") #f)\n        (else (string->symbol name))))\n";
val patched_intern_source_def = Define `patched_intern_source = ^literal`;
Definition cl_intern_span_def:
 cl_intern_span = ((("ports/upstream/shen-cl/primitives.lsp", "f9b11c8a0b57c8492e66094d5e236a8711983e7a"), 4622), 4692)
End
val literal = stringSyntax.fromMLstring "(defun |intern| (String)\n  (intern (|shen-cl.process-intern| String)))\n";
val cl_intern_source_def = Define `cl_intern_source = ^literal`;
Definition cl_pos_span_def:
 cl_pos_span = ((("ports/upstream/shen-cl/primitives.lsp", "f9b11c8a0b57c8492e66094d5e236a8711983e7a"), 24087), 24369)
End
val literal = stringSyntax.fromMLstring "(defun |pos| (x n)\n  (cond\n    ((not (stringp x))\n     (error \"~A is not a string~%\" x))\n    ((or (not (integerp n)) (minusp n) (>= n (length x)))\n     (error \"~A is not a natural number less than the length of the string~%\" n))\n    (t (make-string 1 :initial-element (char x n)))))\n";
val cl_pos_source_def = Define `cl_pos_source = ^literal`;
Definition cl_tlstr_span_def:
 cl_tlstr_span = ((("ports/upstream/shen-cl/primitives.lsp", "f9b11c8a0b57c8492e66094d5e236a8711983e7a"), 24371), 24502)
End
val literal = stringSyntax.fromMLstring "(defun |tlstr| (x)\n  (if (and (stringp x) (plusp (length x)))\n      (subseq x 1)\n      (error \"~S is not a non-empty string~%\" x)))\n";
val cl_tlstr_source_def = Define `cl_tlstr_source = ^literal`;
Definition cl_n_to_string_span_def:
 cl_n_to_string_span = ((("ports/upstream/shen-cl/primitives.lsp", "f9b11c8a0b57c8492e66094d5e236a8711983e7a"), 24673), 24885)
End
val literal = stringSyntax.fromMLstring "(defun |n->string| (n)\n  (let ((c (and (integerp n) (not (minusp n)) (< n char-code-limit) (code-char n))))\n    (if c\n        (make-string 1 :initial-element c)\n        (error \"~A is not a natural number~%\" n))))\n";
val cl_n_to_string_source_def = Define `cl_n_to_string_source = ^literal`;
Definition cl_string_to_n_span_def:
 cl_string_to_n_span = ((("ports/upstream/shen-cl/primitives.lsp", "f9b11c8a0b57c8492e66094d5e236a8711983e7a"), 24887), 25025)
End
val literal = stringSyntax.fromMLstring "(defun |string->n| (s)\n  (if (and (stringp s) (= 1 (length s)))\n      (char-code (char s 0))\n      (error \"~S is not a unit string~%\" s)))\n";
val cl_string_to_n_source_def = Define `cl_string_to_n_source = ^literal`;
Definition cl_get_address_span_def:
 cl_get_address_span = ((("ports/upstream/shen-cl/primitives.lsp", "f9b11c8a0b57c8492e66094d5e236a8711983e7a"), 20257), 20306)
End
val literal = stringSyntax.fromMLstring "(defun |<-address| (vector n)\n  (svref vector n))\n";
val cl_get_address_source_def = Define `cl_get_address_source = ^literal`;
val _ = export_theory();
