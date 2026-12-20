open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory buriKLControlTheory;
val _ = new_theory "buriKLMetatheory";
Definition running_def:
 running m = case m of MTau _ => T | MIO _ _ => T | _ => F
End
val _ = type_abbrev ("cstate", `` :config # 'w ``);
Inductive cstep:
 (!P oracle pending tick c c' w. pending w = NONE /\ next P c = MTau c' ==>
    cstep P oracle pending tick (c,w) Tau (c',tick w)) /\
 (!P oracle pending tick c q kk r w w'. pending w = NONE /\ next P c = MIO q kk /\ oracle w q r w' ==>
    cstep P oracle pending tick (c,w) (Obs (EvIO q r)) (kk r,w')) /\
 (!P oracle pending tick c w ev. pending w = SOME ev /\ running (next P c) ==>
    cstep P oracle pending tick (c,w) (Obs (EvEnv ev))
      (<|ctl := Halted ev; kont := c.kont; mem := c.mem|>,w))
End
Definition cfinal_def:
 cfinal P (c,w) out = final P c out
End
Definition oracle_deterministic_def:
 oracle_deterministic (oracle:'w -> request -> response -> 'w -> bool) <=> !w q r1 w1 r2 w2. oracle w q r1 w1 ==> oracle w q r2 w2 ==> r1 = r2 /\ w1 = w2
End
Definition behaviors_def:
 behaviors P oracle pending tick c w =
   behaves (cstep P oracle pending tick) (cfinal P) (c,w)
End
Definition graph_def:
 graph (respond:'w -> request -> response # 'w) w q r w' <=> respond w q = (r,w')
End
Definition rstep_def:
 rstep P respond pending tick = cstep P (graph respond) pending tick
End
Definition cnext_def:
 cnext P respond pending tick c w =
   case next P c of
     MTau c' => SOME (case pending w of
       SOME ev => (Obs (EvEnv ev), <|ctl := Halted ev; kont := c.kont; mem := c.mem|>, w)
     | NONE => (Tau,c',tick w))
   | MIO q kk => SOME (case pending w of
       SOME ev => (Obs (EvEnv ev), <|ctl := Halted ev; kont := c.kont; mem := c.mem|>, w)
     | NONE => let (r,w') = respond w q in (Obs (EvIO q r),kk r,w'))
   | _ => NONE
End
Definition add_trace_def:
 add_trace t (v:(value,kl_exn) verdict) = case v of VDone u out => VDone (t ++ u) out | VWrong u => VWrong (t ++ u) | VExhausted u => VExhausted (t ++ u) | other => other
End
Definition run_def:
 run P respond pending tick fuel c w =
   case next P c of
     MFinal out => VDone [] out
   | MWrong _ => VWrong []
   | _ => (case fuel of
       0 => VExhausted []
     | SUC n => (case cnext P respond pending tick c w of
         SOME (l,c',w') => add_trace (trace_of l) (run P respond pending tick n c' w')
       | NONE => VExhausted []))
End
Definition decided_def:
 decided (v:(value,kl_exn) verdict) = case v of VDone _ _ => T | VWrong _ => T | _ => F
End
Definition cstuck_def:
 cstuck P respond pending tick cw = stuck (rstep P respond pending tick) (cfinal P) cw
End
val goals = [
 ("prim_move_running", ``!P p args rest k s. running (prim_move P p args rest k s)``),
 ("call_named_running", ``!P g args k s. running (call_named P g args k s)``),
 ("apply_value_running", ``!P f args k s. running (apply_value P f args k s)``),
 ("eval_move_running", ``!P rho e k s. running (eval_move P rho e k s)``),
 ("ret_move_running", ``!P v f k s. running (ret_move P v f k s)``),
 ("throw_move_running", ``!x f k s. running (throw_move x f k s)``),
 ("final_iff", ``!P c out. final P c out <=> (?v. c.ctl = Ret v /\ c.kont = [] /\ out = Normal v) \/ (?x. c.ctl = Throw x /\ c.kont = [] /\ out = Error x) \/ (?r. c.ctl = Fail r /\ out = ResourceOut r) \/ (?sg. c.ctl = Halted (Signal sg) /\ out = Killed sg) \/ (c.ctl = Halted Cancel /\ out = Cancelled)``),
 ("progress", ``!P c. (?c'. step P c Tau c') \/ (?q kk. !r. step P c (Obs (EvIO q r)) (kk r)) \/ (?out. final P c out) \/ wrong P c``),
 ("wrong_iff", ``!P c. wrong P c <=> ?w. c.ctl = Wrong w``),
 ("stuck_iff_wrong", ``!P c. ((!l c'. ~step P c l c') /\ (!out. ~final P c out)) <=> ?w. c.ctl = Wrong w``),
 ("step_deterministic", ``!P c l1 c1 l2 c2. step P c l1 c1 ==> step P c l2 c2 ==> ((l1 = Tau /\ l2 = Tau /\ c1 = c2) \/ (?q r1 r2. l1 = Obs (EvIO q r1) /\ l2 = Obs (EvIO q r2) /\ (r1 = r2 ==> c1 = c2)))``),
 ("final_no_step", ``!P c out l c'. final P c out ==> ~step P c l c'``),
 ("closed_deterministic", ``!P oracle pending tick. oracle_deterministic oracle ==> deterministic (cstep P oracle pending tick)``),
 ("closed_final_inert", ``!P oracle pending tick. final_inert (cstep P oracle pending tick) (cfinal P)``),
 ("closed_final_unique", ``!P. final_unique (cfinal P)``),
 ("closed_terminates_excludes_divergence", ``!P oracle pending tick. oracle_deterministic oracle ==>
   !c w t out t'. behaviors P oracle pending tick c w (Terminates t out) ==>
     ~behaviors P oracle pending tick c w (Diverges t')``),
 ("closed_terminates_unique", ``!P oracle pending tick. oracle_deterministic oracle ==>
   !c w t1 out1 t2 out2. behaviors P oracle pending tick c w (Terminates t1 out1) ==>
     behaviors P oracle pending tick c w (Terminates t2 out2) ==> t1 = t2 /\ out1 = out2``),
 ("cnext_sound", ``!P respond pending tick c w l c' w'.
   cnext P respond pending tick c w = SOME (l,c',w') ==>
   rstep P respond pending tick (c,w) l (c',w')``),
 ("cnext_complete", ``!P respond pending tick c w l c' w'.
   rstep P respond pending tick (c,w) l (c',w') ==>
   cnext P respond pending tick c w = SOME (l,c',w')``),
 ("wrong_cstuck", ``!P respond pending tick c w why. next P c = MWrong why ==>
   cstuck P respond pending tick (c,w)``),
 ("run_sound", ``!P respond pending tick n c w.
   case run P respond pending tick n c w of
     VDone t out => (?c' w'. star (rstep P respond pending tick) (c,w) t (c',w') /\
                             cfinal P (c',w') out)
   | VWrong t => (?c' w'. star (rstep P respond pending tick) (c,w) t (c',w') /\
                          cstuck P respond pending tick (c',w'))
   | VExhausted t => (?c' w'. star (rstep P respond pending tick) (c,w) t (c',w'))
   | _ => F``),
 ("add_trace_decided", ``!t v. decided (add_trace t v) <=> decided v``),
 ("run_monotone", ``!P respond pending tick n m c w. n <= m ==> decided (run P respond pending tick n c w) ==> run P respond pending tick m c w = run P respond pending tick n c w``),
 ("run_shape", ``!P respond pending tick n c w. (?t out. run P respond pending tick n c w = VDone t out) \/ (?t. run P respond pending tick n c w = VWrong t) \/ (?t. run P respond pending tick n c w = VExhausted t)``),
 ("divergence_exhausts_every_fuel", ``!P respond pending tick c w t. behaves (rstep P respond pending tick) (cfinal P) (c,w) (Diverges t) ==> !n. ?u. run P respond pending tick n c w = VExhausted u``),
 ("star_run", ``!P respond pending tick cw t cw'.
   star (rstep P respond pending tick) cw t cw' ==>
   !c w c' w' out. cw = (c,w) ==> cw' = (c',w') ==> next P c' = MFinal out ==>
     ?n. run P respond pending tick n c w = VDone t out``),
 ("run_complete", ``!P respond pending tick c w t out. behaves (rstep P respond pending tick) (cfinal P) (c,w) (Terminates t out) ==> ?n. run P respond pending tick n c w = VDone t out``)
];
val _ = List.app (fn (id,tm) => if type_of tm = bool andalso null (free_vars tm) then print ("BURI_GOAL KLMetatheory.KLMetatheory." ^ id ^ " UNKNOWN\n") else raise Fail id) goals;
val _ = buriTerm.emit "KLMetatheory.KLMetatheory." goals;
val _ = export_theory();
