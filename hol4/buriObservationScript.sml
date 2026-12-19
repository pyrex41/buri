open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory integerTheory;
val _ = new_theory "buriObservation";
Datatype:
  direction = DIn | DOut
End
Datatype:
  io_error = ENoEntity | EPermission | EBadHandle | ENoSpace | EClosed |
             EShortWrite | EProtocol | EOther num
End
Datatype:
  request = QOpen (num list) direction | QClose num | QRead num num |
            QWrite num (num list) | QTime (num list) | QRandom num
End
Datatype:
  response = ROpened num | RClosed | RRead (num list) | REof |
             RWrote num | RFailed io_error | RTime int | RRandom num
End
Datatype:
  signal = SigInt | SigTerm | SigKill | SigHup | SigOther num
End
Datatype:
  env_event = Signal signal | Cancel
End
Datatype:
  event = EvIO request response | EvEnv env_event
End
Datatype:
  label = Tau | Obs event
End
Definition trace_of_def:
  (trace_of Tau = []) /\ (trace_of (Obs e) = [e])
End
Definition byte_ok_def:
  byte_ok b = (b < 256)
End
Datatype:
  resource = RHeap | RStack
End
Datatype:
 outcome = Normal 'a | Error 'b | ResourceOut resource | Exit int | Killed signal | Cancelled
End
Datatype:
 behavior = Terminates (event list) (('a,'b) outcome)
          | Diverges (event list) | Reacts (num -> event) | GoesWrong (event list)
End
Datatype:
 verdict = VDone (event list) (('a,'b) outcome) | VWrong (event list)
         | VExhausted (event list) | VUnknown | VUnsupported | VRejected
End
Definition write_failed_def:
 (write_failed (EvIO (QWrite h bs) (RFailed err)) = T) /\
 (write_failed (EvIO (QWrite h bs) (RWrote n)) = (n < LENGTH bs)) /\
 (write_failed _ = F)
End
(* Streams are indexed by positions. Bisimulation compares every position. *)
Definition SCons_def:
 (SCons (e:event) (s:num -> event) 0 = e) /\
 (SCons e s (SUC n) = s n)
End
Definition prepend_def:
 (prepend [] s = s) /\ (prepend (e::t) s = SCons e (prepend t s))
End
Definition stream_bisim_def:
 stream_bisim (s:num -> event) r <=> !n. s n = r n
End
Definition in_stream_def:
 in_stream e (s:num -> event) <=> ?n. s n = e
End
Definition occurs_def:
 (occurs e (Terminates t ot) = MEM e t) /\
 (occurs e (Diverges t) = MEM e t) /\
 (occurs e (GoesWrong t) = MEM e t) /\
 (occurs e (Reacts s) = in_stream e s)
End
Definition prefix_of_def:
 (prefix_of t (Terminates u ot) <=> ?v. u = t ++ v) /\
 (prefix_of t (Diverges u) <=> ?v. u = t ++ v) /\
 (prefix_of t (GoesWrong u) <=> ?v. u = t ++ v) /\
 (prefix_of t (Reacts s) <=> ?r. s = prepend t r)
End
Definition verdict_sound_def:
 (verdict_sound bs (VDone t ot) = bs (Terminates t ot)) /\
 (verdict_sound bs (VWrong t) = bs (GoesWrong t)) /\
 (verdict_sound bs (VExhausted t) <=> ?b. bs b /\ prefix_of t b) /\
 (verdict_sound bs _ = T)
End
Definition outcome_match_def:
 (outcome_match rv rx (Normal v) (Normal w) = rv v w) /\
 (outcome_match rv rx (Error x) (Error y) = rx x y) /\
 (outcome_match rv rx (ResourceOut r) (ResourceOut q) = (r=q)) /\
 (outcome_match rv rx (Exit n) (Exit m) = (n=m)) /\
 (outcome_match rv rx (Killed s) (Killed t) = (s=t)) /\
 (outcome_match rv rx Cancelled Cancelled = T) /\
 (outcome_match rv rx _ _ = F)
End
Definition refines_def:
 (refines rv rx (Terminates t a) (Terminates u b) <=> t=u /\ outcome_match rv rx a b) /\
 (refines rv rx (Diverges t) (Diverges u) = (t=u)) /\
 (refines rv rx (Reacts s) (Reacts r) = stream_bisim s r) /\
 (refines rv rx (GoesWrong t) (GoesWrong u) = (t=u)) /\
 (refines rv rx _ _ = F)
End
Definition refines_res_def:
 refines_res rv rx a b <=> refines rv rx a b \/
  ?t r. a = Terminates t (ResourceOut r) /\ prefix_of t b
End
Definition program_refines_def:
 program_refines rv rx tgt src <=> !a. tgt a ==> ?b. src b /\ refines rv rx a b
End
Definition program_refines_res_def:
 program_refines_res rv rx tgt src <=> !a. tgt a ==> ?b. src b /\ refines_res rv rx a b
End
Definition all_terminate_def:
 all_terminate src <=> !b. src b ==> ?t ot. b = Terminates t ot
End
Inductive star:
 (!step s. star step s [] s) /\
 (!step s l u t v. step s l u /\ star step u t v ==> star step s (trace_of l ++ t) v)
End
(* Greatest fixed points as unions of all post-fixed relations. *)
Definition silent_forever_def:
 silent_forever (step:'s -> label -> 's -> bool) s <=>
  ?p. p s /\ !a. p a ==> ?b. step a Tau b /\ p b
End
Definition reacts_forever_def:
 reacts_forever step s strm <=>
  ?p. p s strm /\ !a z. p a z ==> ?t b r.
    star step a t b /\ t <> [] /\ p b r /\ z = prepend t r
End
Definition stuck_def:
 stuck (step:'s -> label -> 's -> bool) (final:'s -> ('a,'b) outcome -> bool) s <=>
   (!l u. ~step s l u) /\ (!ot. ~final s ot)
End
Definition behaves_def:
 (behaves step final s (Terminates t ot) <=> ?u. star step s t u /\ final u ot) /\
 (behaves step final s (Diverges t) <=> ?u. star step s t u /\ silent_forever step u) /\
 (behaves step final s (Reacts r) = reacts_forever step s r) /\
 (behaves step final s (GoesWrong t) <=> ?u. star step s t u /\ stuck step final u)
End
Definition deterministic_def:
 deterministic (step:'s -> label -> 's -> bool) <=>
 !s l u m v. step s l u /\ step s m v ==> l=m /\ u=v
End
Definition final_inert_def:
 final_inert (step:'s -> label -> 's -> bool) (final:'s -> ('a,'b) outcome -> bool) <=>
 !s ot l u. final s ot ==> ~step s l u
End
Definition final_unique_def:
 final_unique (final:'s -> ('a,'b) outcome -> bool) <=>
 !s a b. final s a /\ final s b ==> a=b
End

val goals = [
 ("bisim_in_stream", ``!e x y. stream_bisim x y ==> in_stream e x ==> in_stream e y``),
 ("in_prepend", ``!e t s. MEM e t ==> in_stream e (prepend t s)``),
 ("prefix_occurs", ``!e t b. prefix_of t b ==> MEM e t ==> occurs e b``),
 ("refines_occurs", ``!rv rx a b e. refines rv rx a b ==> occurs e a ==> occurs e b``),
 ("refines_res_occurs", ``!rv rx a b e. refines_res rv rx a b ==> occurs e a ==> occurs e b``),
 ("refinement_preserves_errors", ``!rv rx tgt src t x.
   program_refines rv rx tgt src ==> tgt (Terminates t (Error x)) ==>
   ?y. src (Terminates t (Error y)) /\ rx x y``),
 ("refinement_preserves_errors_res", ``!rv rx tgt src t x.
   program_refines_res rv rx tgt src ==> tgt (Terminates t (Error x)) ==>
   ?y. src (Terminates t (Error y)) /\ rx x y``),
 ("refinement_preserves_events", ``!rv rx tgt src b e.
   program_refines_res rv rx tgt src ==> tgt b ==> occurs e b ==>
   ?a. src a /\ occurs e a``),
 ("refinement_preserves_failed_writes", ``!rv rx tgt src b e.
   program_refines_res rv rx tgt src ==> tgt b ==> occurs e b ==> write_failed e ==>
   ?a. src a /\ occurs e a /\ write_failed e``),
 ("divergence_not_hidden", ``!rv rx t b. refines_res rv rx (Diverges t) b ==> b = Diverges t``),
 ("diverging_target_needs_diverging_source", ``!rv rx tgt src t.
   program_refines_res rv rx tgt src ==> tgt (Diverges t) ==> src (Diverges t)``),
 ("terminating_source_forbids_divergence", ``!rv rx tgt src t.
   program_refines_res rv rx tgt src ==> all_terminate src ==> ~tgt (Diverges t)``),
 ("strict_refinement_preserves_resource_failure", ``!rv rx tgt src t r.
   program_refines rv rx tgt src ==> tgt (Terminates t (ResourceOut r)) ==>
   src (Terminates t (ResourceOut r))``),
 ("exhaustion_claims_only_prefix", ``!bs t b.
   bs b ==> prefix_of t b ==> verdict_sound bs (VExhausted t)``),
 ("star_trans", ``!step a t b u c. star step a t b ==> star step b u c ==> star step a (t ++ u) c``),
 ("silent_forever_inert", ``!step final. final_inert step final ==>
   !s ot. silent_forever step s ==> ~final s ot``),
 ("silent_forever_stuck", ``!step final s. silent_forever step s ==> ~stuck step final s``),
 ("silent_forever_unique_step", ``!step. deterministic step ==>
   !s l u. silent_forever step s ==> step s l u ==> l = Tau /\ silent_forever step u``),
 ("silent_forever_star", ``!step. deterministic step ==>
   !s t u. silent_forever step s ==> star step s t u ==> t = [] /\ silent_forever step u``),
 ("star_final_after_silent", ``!step final. deterministic step ==> final_inert step final ==>
   !s t u ot t2 v. star step s t u ==> final u ot ==> star step s t2 v ==> silent_forever step v ==> F``),
 ("star_halt_after_silent", ``!step. deterministic step ==>
   !s t u. star step s t u ==> (!l v. ~step u l v) ==>
   !t2 w. star step s t2 w ==> silent_forever step w ==> F``),
 ("wrong_excludes_divergence", ``!step final. deterministic step ==> !s t u.
   behaves step final s (GoesWrong t) ==> ~behaves step final s (Diverges u)``),
 ("terminates_excludes_divergence", ``!step final. deterministic step ==> final_inert step final ==>
   !s t ot u. behaves step final s (Terminates t ot) ==> ~behaves step final s (Diverges u)``),
 ("star_det_final", ``!step final. deterministic step ==> final_inert step final ==> final_unique final ==>
   !s t u a v w b. star step s t u ==> final u a ==> star step s v w ==> final w b ==>
   t = v /\ a = b``),
 ("terminates_unique", ``!step final. deterministic step ==> final_inert step final ==> final_unique final ==>
   !s t a v b. behaves step final s (Terminates t a) ==> behaves step final s (Terminates v b) ==>
   t = v /\ a = b``)
];
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm)
  then print ("BURI_GOAL Observation.Observation." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals;
val _ = buriTerm.emit "Observation.Observation." goals;
val _ = export_theory();
