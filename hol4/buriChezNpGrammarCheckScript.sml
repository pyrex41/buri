open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriChezNpReaderTheory buriChezNpGrammarTheory
     buriChezNpLanguagesInputTheory buriChezNpSyntaxTheory;
val _ = new_theory "buriChezNpGrammarCheck";

val goals = [
 ("np_languages_form_count", “LENGTH np_language_spans = 28”),
 ("np_languages_spans_complete", “spans_complete np_languages_source np_language_spans = T”),
 ("np_languages_resolved", “grammars_of_source np_languages_source np_language_spans = SOME generated_grammars”),
 ("np_language_names", “MAP FST generated_grammars =
  ["L1"; "L2"; "L3"; "L4"; "L4.5"; "L4.75"; "L4.875"; "L4.9375"; "L5"; "L6"; "L7";
   "L9"; "L9.5"; "L9.75"; "L10"; "L10.5"; "L11"; "L12"; "L12.5"; "L13"; "L13.5";
   "L14"; "L15a"; "L15b"; "L15c"; "L15d"; "L15e"; "L16"]”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ChezNpGrammarCheck." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezNpGrammarCheck." goals;
val _ = export_theory();
