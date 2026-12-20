open HolKernel Parse boolLib bossLib arithmeticTheory stringTheory listTheory;
val _ = new_theory "buriStockDivisionInput";
val literal = stringSyntax.fromMLstring "(define (non-rational-/ x y)\n  (let ((result (/ x y)))\n    (if (integer? result)\n        result\n        (inexact result))))\n";
val stock_division_source_def = Define `stock_division_source = ^literal`;
val _ = export_theory();
