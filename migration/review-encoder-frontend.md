# Encoder frontend statement review

An independent source comparison covered the replacement EncoderFrontend,
EncoderFrontendTests and CaptureTag theories in the corresponding SHA256
manifests. The comparisons covered recursive fuel consumption, literal and
variable decoding, binder checks, primitive constants, rejection of effectful
or mixed range operands, record checks, coverage, byte tagging, admitted
numbers up to 256 inclusive and recursive depth. Recheck on dependency changes.

The registered inventory contains nine frontend propositions, three
decidable-equality obligations, sixteen ground examples and six tag
propositions. The example count comes from the compiled declarations and
source IDs. Equality decisions are represented by Boolean predicates with
positive and negative implications. They do not extract Rocq decision code.
The five additional HOL4 evaluation probes exercise both success and failure.
They do not establish reachability of full-program acceptance.

The earlier incomplete draft returning NONE on all inputs was discarded.
Its acceptance implications could have been vacuous. Full semantic review of
the imported definitions, explicit witnesses for the program-level premises,
the separate EncoderKLambda capture review and HOL4 proof replay remain open.
