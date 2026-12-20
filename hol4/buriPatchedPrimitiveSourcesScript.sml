open HolKernel Parse boolLib bossLib arithmeticTheory stringTheory listTheory;
val _ = new_theory "buriPatchedPrimitiveSources";
Definition patched_multiply_span_def:
 patched_multiply_span = (29035, 29386)
End
val literal = stringSyntax.fromMLstring "(defun |shen-cl.multiply| (x y)\n  (cond ((and (typep x 'fixnum) (typep y 'fixnum)) (* x y))\n        ((and (typep x 'double-float) (typep y 'double-float))\n         (if (or (zerop x) (zerop y)) 0 (* x y)))\n        ((and (numberp x) (numberp y) (or (zerop x) (zerop y))) 0)\n        (t (* (|shen-cl.double-precision| x) (|shen-cl.double-precision| y)))))\n";
val patched_multiply_source_def = Define `patched_multiply_source = ^literal`;
val _ = export_theory();
