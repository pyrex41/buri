open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriNativeTheory buriObserverInputTheory;
val _ = new_theory "buriObserverIO";

(* Rocq nth with Nil as the default, including for a short capture. *)
Definition nth_nil_def:
 nth_nil n xs = if n < LENGTH xs then EL n xs else Nil
End
Definition entry_def:
 entry = case observer_nodes of SOME ds => nth_nil 2 ds | NONE => Nil
End
Definition bindings_def:
 bindings = case elements entry of
   SOME [_;_;e] =>
     (case elements e of
        SOME [_;bs;_] => (case elements bs of SOME xs => xs | NONE => [])
      | _ => [])
 | _ => []
End
Definition entry_body_def:
 entry_body = case elements entry of
   SOME [_;_;e] => (case elements e of SOME [_;_;b] => b | _ => Nil)
 | _ => Nil
End
Definition q_def:
 q x = L [Symbol "quote"; Symbol x]
End
Definition occurrences_def:
 (occurrences name (Symbol s) = if name = s then 1 else 0) /\
 (occurrences name (Pair a b) = occurrences name a + occurrences name b) /\
 (occurrences name _ = 0)
End
Definition binding_names_def:
 binding_names = MAP (λb. case elements b of
   SOME (Symbol name::_) => name | _ => "") bindings
End

val goals = [
 ("entry_from_capture", ``
   observer_nodes = SOME (case observer_nodes of SOME xs => xs | NONE => []) /\
   (case observer_nodes of SOME xs => nth_nil 2 xs = entry | NONE => F)``),
 ("source_read_parse_snapshot", ``
   nth_nil 3 bindings = L [Symbol "W5979"; L [Symbol "kl:read-file-as-string"; Symbol "V5973"]] /\
   nth_nil 4 bindings = L [Symbol "W5980"; L [Symbol "kl:set"; q "buri.observed-source"; Symbol "W5979"]] /\
   nth_nil 5 bindings = L [Symbol "W5981"; L [Symbol "kl:buri.observe-forms";
     L [Symbol "kl:read-from-string"; Symbol "W5979"]]] /\
   (case elements entry_body of
      SOME (_::first_write::_) => first_write = L [Symbol "kl:buri.checked-write";
        L [Symbol "string-append"; Symbol "V5974"; Text ".source"]; Symbol "W5979"]
    | _ => F)``),
 ("single_source_read_token", ``occurrences "kl:read-file-as-string" entry = 1``),
 ("single_source_parse_token", ``occurrences "kl:read-from-string" entry = 1``),
 ("source_binding_unique", ``LENGTH (FILTER (λs. s = "W5979") binding_names) = 1``),
 ("all_entry_writes_checked", ``
   occurrences "kl:buri.checked-write" entry = 3 /\
   occurrences "kl:write-to-file" entry = 0``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ObserverIO.ObserverIO." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ObserverIO.ObserverIO." goals;
val _ = export_theory();
