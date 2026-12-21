# AtlasShen — importing the certificate verifier

Run `./import32/run` from the Atlas root in the existing HOL4 environment. Set JIT_ROOT to the Shen JIT directory containing build/shen-jit. This command runs the previous checker and v18 audits, exercises F3, F2 and F1 in Shen, compares the generated equations with source.sml, builds AtlasShen and reloads it in a fresh kernel. It checks five principal conclusions by alpha equivalence and all 19 against ledger.json. See results/hol.txt for the printed theorems. The earlier check32 ledger is retained as a historical dependency.

## What is imported

The build uses Shen read-file on check32/check.shen with the live prelude. The read script passes the resulting forms to import.py. This small translator normalizes list constructors, currying, conjunctions and the two lambda forms. It independently parses the same text and requires agreement on the ten definitions reachable from cc.verify. The native reader's normalized forms drive equation generation. The prelude, symbol vocabulary and the select/collect call positions must agree with the existing Atlas embedding.

The imported functions are pattern, pats, key, history, path, edges, cover, rows, distinct and verify in the cc namespace. Ordered clauses become HOL recursive equations, repeated pattern variables become guards, and a key mismatch continues lookup in the remaining source table. The two external functions use the existing onlineV3 program. The relational import uses acalls. The executable import uses actual clocked run calls, checks the selector return, and accepts only a successful collector answer with an empty effect trace. Only those two calls require a clock. HOL checks structural recursion for the remaining functions.

The checker models successful Boolean acceptance. The trap-error handler returns false. The import totalizes malformed map/head inputs, and wire_inversion proves that any accepted witness must be a proper list of encoded key/history pairs. The proof uses specWF to establish distinct source names and proper formal lists. The stronger allocationWF domain enters when composing with specCheck.

## What is proved

* raw_verify_equivalence characterizes acceptance on arbitrary supplied data, including the witness wire format.
* execution_correspondence proves pointwise eventual agreement with verify32 for both acceptance and rejection. The bound can depend on the entire input.
* finite_sound excludes false acceptance at any clock. A low clock can still reject a valid certificate.
* execution_specCheck equates specCheck with existence of an accepted raw witness and clock on allocationWF sources.
* execution_closedBound derives the frozen semantic graph condition for every successful finite execution.
* driver_acceptance gives a single witness and threshold for each modeled driver output. No fallback or certificate regeneration is used.

## Remaining trust

The kernel checks the generated HOL equations against the previous verifier. The restricted source translator and its interpretation of Shen syntax, data equality, primitives, external bindings and errors remain trusted. No theorem yet connects arbitrary Shen source bytes or native JIT instructions to the HOL semantics. The source comparison, ABI check and 14 mutation tests detect drift but do not prove compiler correctness. The automatic history finder, boot code and file wrappers are outside this import. As before, arbitrary graphs can contain disconnected rows and the full equivalence quantifies the history witness. These results make no new claim about automatic discovery on such graphs.

For review, compare check32/check.shen with import32/source.sml. To reproduce just the import use `./import32/read | diff -u import32/source.sml -` with pipefail enabled.
