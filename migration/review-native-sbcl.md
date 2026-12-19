# NativeCapture and SbclRepr statement review

An independent source review compared the three NativeCapture and two
SbclRepr statements with the sources and imported representations bound
by `native-capture.sha256` and `sbcl-repr.sha256`. Repeat this comparison
if the inputs or imported semantics change.

The 5,269 literal bits match after concatenation. The checked proposition
retains fuel 100 and count 12. The existential soundness and coverage claims
retain the capture equality, tag, list wrapper and element relations. HOL4
uses EVERY and LIST_REL for Forall and Forall2. The capture refers to the
historical compiler. It provides no production JIT guarantee.

Both layout conjunctions preserve the field comparisons. The emitted HOL
term uses integer negation (integer.int_neg) for the negative fixnum bound
and integer modulus (integer.int_mod) for the NIL tag. The natural exponent
conversion uses the pinned nonnegative lowtag width 4. These are ground
facts about that layout only.

This review covers proposition correspondence. Imported definitions,
artifact provenance, universal migration parity and proof replay remain open.
