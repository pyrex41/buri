open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory
     buriKLPrimitivesTheory buriKLControlTheory buriKLMetatheoryTheory buriKLWellFormedTheory;
val _ = new_theory "buriContractLogic";
val _ = type_abbrev ("pre",``:store -> bool``);
val _ = type_abbrev ("post",``:value -> store -> event list -> bool``);
val _ = type_abbrev ("epost",``:kl_exn -> store -> event list -> bool``);
val _ = type_abbrev ("observer",``:event list -> (value,kl_exn) outcome -> bool``);
Datatype:
 mode = Partial | Total | Always (event -> bool)
End
Datatype:
 footprint = <| fp_locs : num list; fp_globals : num list list; fp_funs : num list list |>
End
Datatype:
 target = TCall (num list) | TApp value
End
Datatype:
 cspec = <| c_name : num list; c_pre : value list -> pre;
            c_post : value list -> store -> post; c_exn : value list -> store -> epost |>
End
Datatype:
 fdef = <| fd_spec : cspec; fd_params : num list list; fd_body : expr |>
End
Datatype:
 tdef = <| td_def : fdef; td_meas : value list -> store -> num |>
End
Definition Footprint_def:
 Footprint ls gs fs = <|fp_locs := ls; fp_globals := gs; fp_funs := fs|>
End
Definition TDef_def:
 TDef d m = <|td_def := d; td_meas := m|>
End
Definition Cfg_def:
 Cfg c k s = <|ctl := c; kont := k; mem := s|>
End
Definition Store_def:
 Store h g f = <|heap := h; gvals := g; gfuns := f|>
End
Definition FDef_def:
 FDef c ps b = <|fd_spec := c; fd_params := ps; fd_body := b|>
End
Definition CSpec_def:
 CSpec x p q e = <|c_name := x; c_pre := p; c_post := q; c_exn := e|>
End
Definition shift_def:
 shift t (Q:post) = \v s u. Q v s (t ++ u)
End
Definition shiftE_def:
 shiftE t (E:epost) = \x s u. E x s (t ++ u)
End
Definition inv_of_def:
 inv_of m = case m of Always Iv => Iv | _ => \ev. T
End
Definition agree_def:
 agree fp s0 s <=> LENGTH (s0.heap) <= LENGTH (s.heap) /\
 (!l. ~ MEM l (fp.fp_locs) ==> l < LENGTH (s0.heap) ==> nth_opt (s.heap) l = nth_opt (s0.heap) l) /\
 (!x. ~ MEM x (fp.fp_globals) ==> lookup x (s.gvals) = lookup x (s0.gvals)) /\
 (!x. ~ MEM x (fp.fp_funs) ==> lookup x (s.gfuns) = lookup x (s0.gfuns))
End
Definition stable_def:
 stable fp (R:pre) <=> !s0 s. agree fp s0 s ==> R s0 ==> R s
End
Definition atom_def:
 atom rho e = case e of
   ENum n => SOME (VNum n) | EStr t => SOME (VStr t) | ESym x => SOME (VSym x)
 | EBool b => SOME (VBool b) | ENil => SOME VNil
 | EVar x => lookup x rho
 | ELam x b => SOME (VLam x b rho) | EFreeze b => SOME (VFrozen b rho)
 | _ => NONE
End
Definition tval_def:
 tval tg = case tg of TCall f => VPartial f [] | TApp fv => fv
End
Definition aframe_def:
 aframe tg done rest rho = case tg of TCall f => KCallArgs f done rest rho | TApp fv => KArgs fv done rest rho
End
Definition policy_ok_def:
 policy_ok P RP <=> (P.stack_limit <> NONE ==> RP RStack) /\ (P.heap_limit <> NONE ==> RP RHeap)
End
Definition obs_ok_def:
 obs_ok RP (Phi:observer) <=> !h r. RP r ==> Phi h (ResourceOut r)
End
Definition safe_def:
 (safe P (Iv:event -> bool) (Phi:observer) 0 h c = T) /\
 (safe P Iv Phi (SUC n) h c = case next P c of
     MTau c' => safe P Iv Phi n h c'
   | MIO q kk => !r. Iv (EvIO q r) /\ safe P Iv Phi n (h ++ [EvIO q r]) (kk r)
   | MFinal out => Phi h out
   | MWrong _ => F)
End
Inductive term:
 (* term_final *)
 (!P Phi h c out. next P c = MFinal out /\ Phi h out ==> term P Phi h c) /\
 (* term_tau *)
 (!P Phi h c c'. next P c = MTau c' /\ term P Phi h c' ==> term P Phi h c) /\
 (* term_io *)
 (!P Phi h c q kk. next P c = MIO q kk /\ (!r. term P Phi (h ++ [EvIO q r]) (kk r)) ==> term P Phi h c)
End
Definition G_def:
 G P m Phi n h c = case m of Total => term P Phi h c | _ => safe P (inv_of m) Phi n h c
End
Definition conts_def:
 conts P m Phi n h k (Q:post) E <=> (!v s t. Q v s t ==> G P m Phi n (h ++ t) (Cfg (Ret v) k s)) /\
 (!x s t. E x s t ==> G P m Phi n (h ++ t) (Cfg (Throw x) k s))
End
Definition sem_at_def:
 sem_at P RP m n (Pre:pre) start Q E <=> !j. j <= n ==> !Phi h k s. obs_ok RP Phi ==> Pre s ==> conts P m Phi j h k Q E ==> G P m Phi j h (start k s)
End
Definition triple_at_def:
 triple_at P RP m n Pre rho e Q E = sem_at P RP m n Pre (\k s. Cfg (Eval rho e) k s) Q E
End
Definition app_at_def:
 app_at P RP m n fv vs Pre Q E = sem_at P RP m n Pre (\k s. Cfg (Ret fv) (KApply vs :: k) s) Q E
End
Definition args_at_def:
 args_at P RP m n (Pre:pre) rho es tg (Qs:value list -> store -> event list -> bool) (E:epost) = case es of
   [] => F
 | a :: rest => !j. j <= n ==> !Phi h k s done. obs_ok RP Phi ==> Pre s ==>
   (!vs s' t. Qs vs s' t ==> G P m Phi j (h ++ t) (Cfg (Ret (tval tg)) (KApply (REVERSE done ++ vs) :: k) s')) ==>
   (!x s' t. E x s' t ==> G P m Phi j (h ++ t) (Cfg (Throw x) k s')) ==>
   G P m Phi j h (Cfg (Eval rho a) (aframe tg done rest rho :: k) s)
End
Definition triple_def:
 triple P RP m Pre rho e Q E = !n. triple_at P RP m n Pre rho e Q E
End
Definition app_sem_def:
 app_sem P RP m fv vs Pre Q E = !n. app_at P RP m n fv vs Pre Q E
End
Definition call_at_def:
 call_at P RP m n c <=> !vs s0.
 app_at P RP m n (VPartial (c.c_name) []) vs (\s. s = s0 /\ c.c_pre vs s0) (c.c_post vs s0) (c.c_exn vs s0)
End
Definition ctx_at_def:
 ctx_at P RP m n Gamma <=> !c. MEM c Gamma ==> call_at P RP m n c
End
(* r_exists indexes by the image of A under Pre. This includes the
   empty image and preserves both universal premises and existential unions. *)
Inductive deriv:
 (* r_val *)
 (!P RP m Gamma rho e v Q E. atom rho e = SOME v ==> deriv P RP m Gamma (\s. Q v s []) rho e Q E) /\
 (* r_unbound *)
 (!P RP m Gamma rho x Q E. lookup x rho = NONE ==> deriv P RP m Gamma (\s. E (XUnboundVar x) s []) rho (EVar x) Q E) /\
 (* r_let *)
 (!P RP m Gamma Pre rho x a b R Q E. deriv P RP m Gamma Pre rho a R E /\
     (!v s1 t1. R v s1 t1 ==> deriv P RP m Gamma (\s. s = s1) ((x, v) :: rho) b (shift t1 Q) (shiftE t1 E)) ==>
     deriv P RP m Gamma Pre rho (ELet x a b) Q E) /\
 (* r_if *)
 (!P RP m Gamma Pre rho c a b R Q E. deriv P RP m Gamma Pre rho c R E /\
     (!s1 t1. R (VBool T) s1 t1 ==> deriv P RP m Gamma (\s. s = s1) rho a (shift t1 Q) (shiftE t1 E)) /\
     (!s1 t1. R (VBool F) s1 t1 ==> deriv P RP m Gamma (\s. s = s1) rho b (shift t1 Q) (shiftE t1 E)) /\
     (!v s1 t1. R v s1 t1 ==> (!bb. v <> VBool bb) ==> E XNotBoolean s1 t1) ==>
     deriv P RP m Gamma Pre rho (EIf c a b) Q E) /\
 (* r_type *)
 (!P RP m Gamma Pre rho a Q E. deriv P RP m Gamma Pre rho a Q E ==> deriv P RP m Gamma Pre rho (EType a) Q E) /\
 (* r_defun *)
 (!P RP m Gamma rho f ps b Q E. nodupb ps = T ==>
     deriv P RP m Gamma (\s. Q (VSym f) (Store (s.heap) (s.gvals) ((f, FUser ps b) :: s.gfuns)) []) rho (EDefun f ps b) Q E) /\
 (* r_defun_bad *)
 (!P RP m Gamma rho f ps b Q E. nodupb ps = F ==>
     deriv P RP m Gamma (\s. E XBadDefinition s []) rho (EDefun f ps b) Q E) /\
 (* r_trap *)
 (!P RP m Gamma Pre rho a hd R Rh Q E. deriv P RP m Gamma Pre rho a Q R /\
     (!x s1 t1. R x s1 t1 ==> deriv P RP m Gamma (\s. s = s1) rho hd (Rh x t1) (shiftE t1 E)) /\
     (!x s1 t1 hv s2 t2. R x s1 t1 ==> Rh x t1 hv s2 t2 ==>
        appj P RP m Gamma hv [VExn x] (\s. s = s2) (shift (t1 ++ t2) Q) (shiftE (t1 ++ t2) E)) ==>
     deriv P RP m Gamma Pre rho (ETrap a hd) Q E) /\
 (* r_app *)
 (!P RP m Gamma Pre rho hd args R Qs Q E. deriv P RP m Gamma Pre rho hd R E /\
     (!fv s1 t1. R fv s1 t1 ==> dargs P RP m Gamma (\s. s = s1) rho args (TApp fv) (Qs fv t1) (shiftE t1 E)) /\
     (!fv s1 t1 vs s2 t2. R fv s1 t1 ==> Qs fv t1 vs s2 t2 ==>
        appj P RP m Gamma fv vs (\s. s = s2) (shift (t1 ++ t2) Q) (shiftE (t1 ++ t2) E)) ==>
     deriv P RP m Gamma Pre rho (EApp hd args) Q E) /\
 (* r_app0 *)
 (!P RP m Gamma Pre rho hd R Q E. deriv P RP m Gamma Pre rho hd R E /\
     (!fv s1 t1. R fv s1 t1 ==> appj P RP m Gamma fv [] (\s. s = s1) (shift t1 Q) (shiftE t1 E)) ==>
     deriv P RP m Gamma Pre rho (EApp hd []) Q E) /\
 (* r_call *)
 (!P RP m Gamma Pre rho f args Qs Q E. dargs P RP m Gamma Pre rho args (TCall f) Qs E /\
     (!vs s1 t1. Qs vs s1 t1 ==> appj P RP m Gamma (VPartial f []) vs (\s. s = s1) (shift t1 Q) (shiftE t1 E)) ==>
     deriv P RP m Gamma Pre rho (ECall f args) Q E) /\
 (* r_call0 *)
 (!P RP m Gamma Pre rho f Q E. appj P RP m Gamma (VPartial f []) [] Pre Q E ==> deriv P RP m Gamma Pre rho (ECall f []) Q E) /\
 (* r_conseq *)
 (!P RP m Gamma Pre Pre' rho e Q Q' E E'. deriv P RP m Gamma Pre' rho e Q' E' /\ (!s. Pre s ==> Pre' s) /\
     (!v s t. Q' v s t ==> Q v s t) /\ (!x s t. E' x s t ==> E x s t) ==> deriv P RP m Gamma Pre rho e Q E) /\
 (* r_exists *)
 (!P RP m Gamma family rho e Q E. (!p. family p ==> deriv P RP m Gamma p rho e Q E) ==> deriv P RP m Gamma (\s. ?p. family p /\ p s) rho e Q E) /\
 (* r_frame *)
 (!P RP m Gamma Pre rho e Q E fp R.
     (!s0. deriv P RP m Gamma (\s. s = s0 /\ Pre s) rho e
        (\v s t. Q v s t /\ agree fp s0 s) (\x s t. E x s t /\ agree fp s0 s)) /\
     stable fp R ==>
     deriv P RP m Gamma (\s. Pre s /\ R s) rho e (\v s t. Q v s t /\ R s) (\x s t. E x s t /\ R s)) /\
 (* da_one *)
 (!P RP m Gamma Pre rho a tg Qs E. deriv P RP m Gamma Pre rho a (\v. Qs [v]) E ==> dargs P RP m Gamma Pre rho [a] tg Qs E) /\
 (* da_cons *)
 (!P RP m Gamma Pre rho a a' rest tg R Qs E. deriv P RP m Gamma Pre rho a R E /\
     (!v s1 t1. R v s1 t1 ==> dargs P RP m Gamma (\s. s = s1) rho (a' :: rest) tg
        (\vs s2 t2. Qs (v :: vs) s2 (t1 ++ t2)) (shiftE t1 E)) ==>
     dargs P RP m Gamma Pre rho (a :: a' :: rest) tg Qs E) /\
 (* aj_sem *)
 (!P RP m Gamma fv vs Pre Q E. app_sem P RP m fv vs Pre Q E ==> appj P RP m Gamma fv vs Pre Q E) /\
 (* aj_ctx *)
 (!P RP m Gamma c prev vs Pre Q E. MEM c Gamma /\
     (!s. Pre s ==> c.c_pre (prev ++ vs) s /\
        (!v s' t. c.c_post (prev ++ vs) s v s' t ==> Q v s' t) /\
        (!x s' t. c.c_exn (prev ++ vs) s x s' t ==> E x s' t)) ==>
     appj P RP m Gamma (VPartial (c.c_name) prev) vs Pre Q E) /\
 (* aj_partial *)
 (!P RP m Gamma f prev vs Pre Q E.
     (!s. Pre s ==> ?d. lookup f (s.gfuns) = SOME d /\ LENGTH (prev ++ vs) < fun_arity d /\
        Q (VPartial f (prev ++ vs)) s []) ==>
     appj P RP m Gamma (VPartial f prev) vs Pre Q E) /\
 (* aj_lam *)
 (!P RP m Gamma x b rho' a Pre Q E. deriv P RP m Gamma Pre ((x, a) :: rho') b Q E ==> appj P RP m Gamma (VLam x b rho') [a] Pre Q E) /\
 (* aj_frozen *)
 (!P RP m Gamma b rho' Pre Q E. deriv P RP m Gamma Pre rho' b Q E ==> appj P RP m Gamma (VFrozen b rho') [] Pre Q E)
End
(* HOL4 generates joint induction for deriv, dargs and appj.
   Rocq's deriv_mut, dargs_mut, appj_mut and deriv_combined are schemes. *)
val _ = List.app (fn th => if null (hyp th) then ()
                          else raise Fail "conditional inductive definition")
                 [term_rules, term_ind, deriv_rules, deriv_ind];

Definition binds_def:
 binds fnDef <=> !vs s. (fnDef.fd_spec).c_pre vs s ==>
 lookup ((fnDef.fd_spec).c_name) (s.gfuns) = SOME (FUser (fnDef.fd_params) (fnDef.fd_body)) /\
 LENGTH vs = LENGTH (fnDef.fd_params)
End
Definition body_ok_def:
 body_ok P RP m Gamma fnDef <=> !vs s0. (fnDef.fd_spec).c_pre vs s0 ==>
 deriv P RP m Gamma (\s. s = s0) (buriKLWellFormed$combine (fnDef.fd_params) vs) (fnDef.fd_body)
   ((fnDef.fd_spec).c_post vs s0) ((fnDef.fd_spec).c_exn vs s0)
End
Definition restrict_def:
 restrict td b = let c = (td.td_def).fd_spec in
 CSpec (c.c_name) (\vs s. c.c_pre vs s /\ td.td_meas vs s < b) (c.c_post) (c.c_exn)
End
Definition ctx_below_def:
 ctx_below Ts Gx b = MAP (\td. restrict td b) Ts ++ Gx
End
Definition body_ok_total_def:
 body_ok_total P RP Ts Gx td <=> !vs s0. ((td.td_def).fd_spec).c_pre vs s0 ==>
 deriv P RP Total (ctx_below Ts Gx (td.td_meas vs s0)) (\s. s = s0)
   (buriKLWellFormed$combine ((td.td_def).fd_params) vs) ((td.td_def).fd_body)
   (((td.td_def).fd_spec).c_post vs s0) (((td.td_def).fd_spec).c_exn vs s0)
End
Definition top_def:
 top RP (Q:post) (E:epost) : observer = \t out. case out of
   Normal v => ?s. Q v s t
 | Error x => ?s. E x s t
 | ResourceOut r => RP r
 | _ => F
End
Definition none_def:
 none (w:'w) = (NONE:env_event option)
End
Definition closed_step_def:
 closed_step P oracle tick = cstep P oracle none tick
End
Definition oracle_total_def:
 oracle_total (oracle:'w -> request -> response -> 'w -> bool) = !w q. ?r w'. oracle w q r w'
End
Definition krun_def:
 krun P respond tick = run P respond none tick
End
val goals = [
 ("safe_next", ``!P. !Iv Phi n h c1 c2. next P c1 = next P c2 ==> safe P Iv Phi n h c1 ==> safe P Iv Phi n h c2``),
 ("term_next", ``!P. !Phi h c1 c2. next P c1 = next P c2 ==> term P Phi h c1 ==> term P Phi h c2``),
 ("G_next", ``!P. !m Phi n h c1 c2. next P c1 = next P c2 ==> G P m Phi n h c1 ==> G P m Phi n h c2``),
 ("safe_S", ``!P. !Iv Phi n h c. safe P Iv Phi (SUC n) h c = (case next P c of
     MTau c' => safe P Iv Phi n h c'
   | MIO q kk => !r. Iv (EvIO q r) /\ safe P Iv Phi n (h ++ [EvIO q r]) (kk r)
   | MFinal out => Phi h out
   | MWrong _ => F )``),
 ("safe_down", ``!P. !Iv Phi n h c. safe P Iv Phi (SUC n) h c ==> safe P Iv Phi n h c``),
 ("G_down", ``!P. !m Phi n h c. G P m Phi (SUC n) h c ==> G P m Phi n h c``),
 ("G_le", ``!P. !m Phi j n h c. j <= n ==> G P m Phi n h c ==> G P m Phi j h c``),
 ("G_tau", ``!P. !m Phi n h c c'. next P c = MTau c' ==> G P m Phi n h c' ==> G P m Phi (SUC n) h c``),
 ("G_tau_same", ``!P. !m Phi n h c c'. next P c = MTau c' ==> G P m Phi n h c' ==> G P m Phi n h c``),
 ("G_final", ``!P. !m Phi n h c out. next P c = MFinal out ==> Phi h out ==> G P m Phi n h c``),
 ("G_io", ``!P. !m Phi n h c q kk. next P c = MIO q kk ==>
 (!r. inv_of m (EvIO q r) /\ G P m Phi n (h ++ [EvIO q r]) (kk r)) ==> G P m Phi (SUC n) h c``),
 ("G_fail", ``!P RP. !m Phi n h r k s. obs_ok RP Phi ==> RP r ==> G P m Phi n h (Cfg (Fail r) k s)``),
 ("G_zero", ``!P. !m Phi h c. m <> Total ==> G P m Phi 0 h c``),
 ("G_push", ``!P RP. !m Phi n h f k c s. policy_ok P RP ==> obs_ok RP Phi ==>
 G P m Phi n h (Cfg c (f :: k) s) ==> G P m Phi n h (push P f k c s)``),
 ("sem_down", ``!P RP. !m n j Pre start Q E. j <= n ==> sem_at P RP m n Pre start Q E ==> sem_at P RP m j Pre start Q E``),
 ("ctx_down", ``!P RP. !m n j Gamma. j <= n ==> ctx_at P RP m n Gamma ==> ctx_at P RP m j Gamma``),
 ("conts_weaken", ``!P. !m Phi n h k Q Q' E E'. conts P m Phi n h k Q E ==>
 (!v s t. Q' v s t ==> Q v s t) ==> (!x s t. E' x s t ==> E x s t) ==> conts P m Phi n h k Q' E'``),
 ("sem_conseq", ``!P RP. !m n Pre Pre' start Q Q' E E'. sem_at P RP m n Pre' start Q' E' ==>
 (!s. Pre s ==> Pre' s) ==> (!v s t. Q' v s t ==> Q v s t) ==> (!x s t. E' x s t ==> E x s t) ==>
 sem_at P RP m n Pre start Q E``),
 ("atom_next", ``!P. !rho e v k s. atom rho e = SOME v ==> next P (Cfg (Eval rho e) k s) = MTau (Cfg (Ret v) k s)``),
 ("throw_next", ``!P. !x f k s. (!hd rho. f <> KTrap hd rho) ==> next P (Cfg (Throw x) (f :: k) s) = MTau (Cfg (Throw x) k s)``),
 ("aframe_not_trap", ``!tg done rest rho hd rho'. aframe tg done rest rho <> KTrap hd rho'``),
 ("aframe_last", ``!P. !tg done rho v k s.
 next P (Cfg (Ret v) (aframe tg done [] rho :: k) s) = next P (Cfg (Ret (tval tg)) (KApply (REVERSE done ++ [v]) :: k) s)``),
 ("aframe_more", ``!P. !tg done a rest rho v k s.
 next P (Cfg (Ret v) (aframe tg done (a :: rest) rho :: k) s) = MTau (Cfg (Eval rho a) (aframe tg (v :: done) rest rho :: k) s)``),
 ("partial_app_next", ``!P. !f prev vs k s.
 next P (Cfg (Ret (VPartial f prev)) (KApply vs :: k) s) = next P (Cfg (Ret (VPartial f [])) (KApply (prev ++ vs) :: k) s)``),
 ("soundness", ``!P RP. policy_ok P RP ==> !m Gamma n. ctx_at P RP m n Gamma ==>
 (!Pre rho e Q E. deriv P RP m Gamma Pre rho e Q E ==> triple_at P RP m n Pre rho e Q E) /\
 (!Pre rho es tg Qs E. dargs P RP m Gamma Pre rho es tg Qs E ==> args_at P RP m n Pre rho es tg Qs E) /\
 (!fv vs Pre Q E. appj P RP m Gamma fv vs Pre Q E ==> app_at P RP m n fv vs Pre Q E)``),
 ("deriv_sound", ``!P RP. policy_ok P RP ==> !m Gamma Pre rho e Q E. (!n. ctx_at P RP m n Gamma) ==>
 deriv P RP m Gamma Pre rho e Q E ==> triple P RP m Pre rho e Q E``),
 ("appj_sound", ``!P RP. policy_ok P RP ==> !m Gamma fv vs Pre Q E. (!n. ctx_at P RP m n Gamma) ==>
 appj P RP m Gamma fv vs Pre Q E ==> app_sem P RP m fv vs Pre Q E``),
 ("body_next", ``!P. !fnDef vs s k. binds fnDef ==> (fnDef.fd_spec).c_pre vs s ==>
 next P (Cfg (Ret (VPartial ((fnDef.fd_spec).c_name) [])) (KApply vs :: k) s) =
 MTau (Cfg (Eval (buriKLWellFormed$combine (fnDef.fd_params) vs) (fnDef.fd_body)) k s)``),
 ("body_call", ``!P RP. !m n fnDef. binds fnDef ==>
 (!vs s0. (fnDef.fd_spec).c_pre vs s0 ==>
    triple_at P RP m n (\s. s = s0) (buriKLWellFormed$combine (fnDef.fd_params) vs) (fnDef.fd_body)
      ((fnDef.fd_spec).c_post vs s0) ((fnDef.fd_spec).c_exn vs s0)) ==>
 call_at P RP m (SUC n) (fnDef.fd_spec)``),
 ("rec_partial", ``!P RP. policy_ok P RP ==> !m Fs Gx. m <> Total ==>
 (!n. ctx_at P RP m n Gx) ==> EVERY binds Fs ==>
 EVERY (body_ok P RP m (MAP (\d. d.fd_spec) Fs ++ Gx)) Fs ==>
 !n. ctx_at P RP m n (MAP (\d. d.fd_spec) Fs ++ Gx)``),
 ("restrict_binds", ``!td b. binds (td.td_def) ==> binds (FDef (restrict td b) ((td.td_def).fd_params) ((td.td_def).fd_body))``),
 ("rec_total", ``!P RP. policy_ok P RP ==> !Ts Gx.
 (!n. ctx_at P RP Total n Gx) ==> EVERY (\td. binds (td.td_def)) Ts ==>
 EVERY (body_ok_total P RP Ts Gx) Ts ==>
 !n. ctx_at P RP Total n (MAP (\td. (td.td_def).fd_spec) Ts ++ Gx)``),
 ("top_ok", ``!RP. !Q E. obs_ok RP (top RP Q E)``),
 ("top_conts", ``!P RP. !m n Q E. conts P m (top RP Q E) n [] [] Q E``),
 ("triple_top", ``!P RP. !m Pre rho e Q E s n. triple P RP m Pre rho e Q E ==> Pre s ==>
 G P m (top RP Q E) n [] (Cfg (Eval rho e) [] s)``),
 ("term_star", ``!P oracle tick. !Phi h c w t c' w'. term P Phi h c ==>
 star (closed_step P oracle tick) (c, w) t (c', w') ==> term P Phi (h ++ t) c'``),
 ("term_not_silent", ``!P oracle tick. !Phi h c w. term P Phi h c ==> ~ silent_forever (closed_step P oracle tick) (c, w)``),
 ("star_first", ``!P oracle tick. !a t b. star (closed_step P oracle tick) a t b ==> t <> [] ==>
 ?l a1 t'. (closed_step P oracle tick) a l a1 /\ star (closed_step P oracle tick) a1 t' b /\ t = trace_of l ++ t'``),
 ("rf_back", ``!P oracle tick. !a u b stream. star (closed_step P oracle tick) a u b ==> reacts_forever (closed_step P oracle tick) b stream ==> ?T'. reacts_forever (closed_step P oracle tick) a T'``),
 ("term_not_reacts", ``!P oracle tick. !Phi h c w stream. term P Phi h c ==> ~ reacts_forever (closed_step P oracle tick) (c, w) stream``),
 ("term_not_stuck", ``!P oracle tick. !Phi h c w. oracle_total oracle ==> term P Phi h c ==> ~ stuck (closed_step P oracle tick) (cfinal P) (c, w)``),
 ("term_exists", ``!P oracle tick. !Phi h c w. oracle_total oracle ==> term P Phi h c ==>
 ?t c' w' out. star (closed_step P oracle tick) (c, w) t (c', w') /\ final P c' out``),
 ("total_meaning", ``!P RP oracle tick. !Pre rho e Q E s w. policy_ok P RP ==> oracle_total oracle ==>
 triple P RP Total Pre rho e Q E ==> Pre s ==>
 (!b. behaviors P oracle none tick (Cfg (Eval rho e) [] s) w b ==>
    ?t out. b = Terminates t out /\ top RP Q E t out) /\
 (?t out. behaviors P oracle none tick (Cfg (Eval rho e) [] s) w (Terminates t out))``),
 ("safe_star", ``!P oracle tick. !Iv Phi h c w t c' w'. (!n. safe P Iv Phi n h c) ==>
 star (closed_step P oracle tick) (c, w) t (c', w') ==> (!n. safe P Iv Phi n (h ++ t) c') /\ EVERY Iv t``),
 ("star_split_cons", ``!P oracle tick. !a x t b. star (closed_step P oracle tick) a (x :: t) b ==>
 ?am. star (closed_step P oracle tick) a [x] am /\ star (closed_step P oracle tick) am t b``),
 ("prepend_cons", ``!e t stream. prepend (e :: t) stream = SCons e (prepend t stream)``),
 ("reacts_events", ``!P oracle tick. !e stream. in_stream e stream ==> !a. reacts_forever (closed_step P oracle tick) a stream ==>
 ?t b. star (closed_step P oracle tick) a t b /\ MEM e t``),
 ("partial_meaning", ``!P RP oracle tick. !m Pre rho e Q E s w. m <> Total ==> oracle_total oracle ==>
 triple P RP m Pre rho e Q E ==> Pre s ==>
 !b. behaviors P oracle none tick (Cfg (Eval rho e) [] s) w b ==>
 (case b of Terminates t out => top RP Q E t out | GoesWrong _ => F | _ => T ) /\
 (!ev. occurs ev b ==> inv_of m ev)``),
 ("term_run", ``!P respond tick. !Phi h c w. term P Phi h c ==> ?n t out. krun P respond tick n c w = VDone t out /\ Phi (h ++ t) out``),
 ("total_run", ``!P RP respond tick. !Pre rho e Q E s w. triple P RP Total Pre rho e Q E ==> Pre s ==>
 ?n t out. krun P respond tick n (Cfg (Eval rho e) [] s) w = VDone t out /\ top RP Q E t out``),
 ("partial_run", ``!P RP respond tick. !m Pre rho e Q E s w n. m <> Total ==> triple P RP m Pre rho e Q E ==> Pre s ==>
 case krun P respond tick n (Cfg (Eval rho e) [] s) w of
   VDone t out => top RP Q E t out | VWrong _ => F | _ => T``)
];
val _ = List.app (fn (id,tm) => if type_of tm = bool andalso null (free_vars tm) then print ("BURI_GOAL ContractLogic.ContractLogic." ^ id ^ " UNKNOWN\n") else raise Fail id) goals;
val _ = buriTerm.emit "ContractLogic.ContractLogic." goals;
val _ = export_theory();
