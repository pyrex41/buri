open HolKernel Parse boolLib bossLib arithmeticTheory listTheory stringTheory
     optionTheory buriNativeTheory buriNativeHelpersTheory
     buriObserverEffectsTheory buriCheckedIOInputTheory;
val _ = new_theory "buriCheckedFileIO";

Definition program_def:
 program = checked_io_program ++ buriNativeHelpers$helpers
End
Definition P_def:
 P = buriNative$lookup program
End
Definition file_lookup_def:
 file_lookup path files = case files of
   Pair (Pair (Text name) (Text contents)) rest =>
     if path = name then SOME contents else file_lookup path rest
 | _ => NONE
End
val _ = type_abbrev ("writer", ``:string -> string -> value -> result # value``);
Definition operation_def:
 operation (write:writer) name vs files =
 case (name,vs) of
   ("kl:write-to-file",[Text path;Text requested]) =>
     (let (r,updated) = write path requested files in
      Out r updated [WriteFile (Text path) (Text requested) r])
 | ("kl:read-file-as-string",[Text path]) =>
     (case file_lookup path files of
        SOME actual => Out (Returned (Text actual)) files [ReadFile (Text path) (Text actual)]
      | NONE => Out Unsupported files [ReadFile (Text path) Nil])
 | _ => Out (external name vs) files []
End
Definition invoke_def:
 invoke fuel write path text files =
 case buriNative$lookup program "kl:buri.checked-write" of
   SOME d => eval_with fuel P (operation write) (arguments (params d) [Text path;Text text]) (body d) files
 | NONE => Out Unsupported files []
End
Definition mismatch_def:
 mismatch = Raised (Symbol "buri.checked-write") (Text "Snapshot write verification failed")
End
Definition expected_def:
 expected path requested r updated = case r of
   Returned _ => (case file_lookup path updated of
     SOME actual => Out (if actual = requested then Returned (Text requested) else mismatch)
       updated [WriteFile (Text path) (Text requested) r;ReadFile (Text path) (Text actual)]
   | NONE => Out Unsupported updated [WriteFile (Text path) (Text requested) r;ReadFile (Text path) Nil])
 | _ => Out r updated [WriteFile (Text path) (Text requested) r]
End
Definition initial_def:
 initial path text = arguments ["V5984";"V5985"] [Text path;Text text]
End
Definition write_expr_def:
 write_expr = Call "kl:write-to-file" [Var "V5984";Var "V5985"]
End
Definition read_expr_def:
 read_expr = Call "kl:read-file-as-string" [Var "V5984"]
End

val goals = [
 ("write_stage", ``!n write path text previous.
 eval_with (SUC (SUC n)) P (operation write) (initial path text) write_expr previous =
 case write path text previous of (r,updated)=>Out r updated [WriteFile (Text path) (Text text) r]``),
 ("read_stage", ``!n write path text written previous.
 eval_with (SUC (SUC n)) P (operation write) (buriNative$bind (initial path text) "W5986" written) read_expr previous =
 case file_lookup path previous of
 | SOME actual=>Out (Returned (Text actual)) previous [ReadFile (Text path) (Text actual)]
 | NONE=>Out Unsupported previous [ReadFile (Text path) Nil]``),
 ("let_step", ``!n p operation rho name a b previous.
 eval_with (SUC n) p operation rho (Let name a b) previous =
 let res = eval_with n p operation rho a previous in
 case answer res of
 | Returned v=> (let next = eval_with n p operation (buriNative$bind rho name v) b (records res) in
   Out (answer next) (records next) (trace res ++ trace next))
 | _=>res``),
 ("guard_stage", ``!n write path text written actual previous.
 eval_with (SUC (SUC (SUC n))) P (operation write)
 (buriNative$bind (buriNative$bind (initial path text) "W5986" written) "W5987" (Text actual))
 (Call "kl:=" [Var "W5987";Var "V5985"]) previous =
 Out (Returned (Boolean (actual = text))) previous []``),
 ("if_step", ``!n p operation rho c a b previous.
 eval_with (SUC n) p operation rho (If c a b) previous =
 let res = eval_with n p operation rho c previous in
 case answer res of
 | Returned v=> (let next = eval_with n p operation rho (case v of Boolean F=>b|_=>a) (records res) in
   Out (answer next) (records next) (trace res ++ trace next))
 | _=>res``),
 ("captured_checked_write", ``!write path requested previous r updated.
 write path requested previous = (r,updated) ==>
 invoke 6 write path requested previous = expected path requested r updated``),
 ("successful_write_is_observed", ``!write path text previous v.
 answer (invoke 6 write path text previous) = Returned v ==>
 v = Text text /\ file_lookup path (records (invoke 6 write path text previous)) = SOME text``),
 ("corrupt_write_rejected", ``!write path text previous written updated actual.
 write path text previous = (Returned written,updated) ==> file_lookup path updated = SOME actual ==>
 actual <> text ==> answer (invoke 6 write path text previous) = mismatch``),
 ("failed_write_not_read", ``!write path text previous r updated.
 write path text previous = (r,updated) ==> failed r ==>
 invoke 6 write path text previous = Out r updated [WriteFile (Text path) (Text text) r]``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL CheckedFileIO.CheckedFileIO." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CheckedFileIO.CheckedFileIO." goals;
val _ = export_theory();
