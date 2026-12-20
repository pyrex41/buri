open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKRefTheory;
val _ = new_theory "buriJitKRefGround";
val _ = numLib.prefer_num();

val goals = [
 ("fresh_ok_spec", “fresh_ok_spec_statement”),
  ("no_keyword_binders_spec", “no_keyword_binders_spec_statement”),
  ("D_compiled_spec", “!D. D_compiled_spec_statement D”),
  ("runs_srun", “!sealed n c t c'. runs sealed n c t c' ==> srun sealed c t c'”),
 ("srun_runs", “!sealed c t c'. srun sealed c t c' ==> ?n. runs sealed n c t c'”),
 ("srun_nil_Sstar", “!sealed. srun_nil_Sstar_statement sealed”),
 ("step_from_ret_top", “!sealed v s l c1.
    step_r (jit_rules sealed) jit_profile <|ctl := Ret v; kont := []; mem := s|> l c1 ==>
    l = Tau /\ (?x r. (jit_rules sealed).resource_exn r = SOME x /\
                       c1 = <|ctl := Throw x; kont := []; mem := s|>)”),
 ("no_step_from_throw_top", “!sealed x s l c1.
    step_r (jit_rules sealed) jit_profile <|ctl := Throw x; kont := []; mem := s|> l c1 ==> F”),
 ("wext_refl", ``!w. wf_world w ==> wext w w``),
 ("In_compose", ``!w1 w2 a b c.
    MEM (a,b) w1 ==> MEM (b,c) w2 ==> MEM (a,c) (compose_world w1 w2)``),
 ("In_compose_inv", ``!w1 w2 a c.
    MEM (a,c) (compose_world w1 w2) ==> ?b. MEM (a,b) w1 /\ MEM (b,c) w2``),
 ("nodup_fst_uniq", ``!(w:(num # num) list) a b b'.
    ALL_DISTINCT (MAP FST w) ==> MEM (a,b) w ==> MEM (a,b') w ==> b = b'``),
 ("nodup_snd_uniq", “!(w:world) a a' b. ALL_DISTINCT (MAP SND w) ==>
    MEM (a,b) w ==> MEM (a',b) w ==> a = a'”),
 ("filter_fst_nil", “!(w:world) b. ~MEM b (MAP FST w) ==>
    FILTER (\q. b = FST q) w = []”),
 ("filter_fst_small", “!(w:world) b. ALL_DISTINCT (MAP FST w) ==>
    FILTER (\q. b = FST q) w = [] \/ (?q. FILTER (\p. b = FST p) w = [q])”),
 ("wf_compose", “!(w1:world) w2. wf_world w1 ==> wf_world w2 ==>
    wf_world (compose_world w1 w2)”),
 ("wext_compose_id", “!s w1 w2. wext (id_world s) w1 ==> wext (id_world s) w2 ==>
     wext (id_world s) (compose_world w1 w2)”),
 ("id_world_wf", “!s. wf_world (id_world s)”),
 ("id_world_in", “!s l. l < LENGTH s.heap ==> MEM (l,l) (id_world s)”),
 ("id_world_inv", “!s a b. MEM (a,b) (id_world s) ==> a = b /\ a < LENGTH s.heap”),
 ("same_id_trans",
  “!w1 w2 r0 r1 r.
    buriJitKRef$same_id w1 r0 r1 ==> buriJitKRef$same_id w2 r1 r ==>
    buriJitKRef$same_id (compose_world w1 w2) r0 r”),
 ("GVal_partial",
  “!w f0 f as0 as1.
    GVal w (buriKLValue$VPartial f0 as0) (buriKLValue$VPartial f as1) <=>
    f0 = f /\ LIST_REL (GVal w) as0 as1”),
 ("GVal_trans", “GVal_trans_statement”),
 ("Forall2_trans_gen",
  “!(R1:'a -> 'b -> bool) (R2:'b -> 'c -> bool) (R3:'a -> 'c -> bool) l1 l2 l3.
    (!a b c. R1 a b ==> R2 b c ==> R3 a c) ==>
    LIST_REL R1 l1 l2 ==> LIST_REL R2 l2 l3 ==> LIST_REL R3 l1 l3”),
 ("GStore_trans", “GStore_trans_statement”),
  ("GVal_fo", “!w v0 v. fo v ==> GVal w v0 v ==> v0 = v”),
  ("leb_S_false", “!k. (SUC k <= k) = F”),
  ("VRel_unfold", “!sealed D k. VRel sealed D k =
    VBody sealed D (case k of 0 => (\i w a b. F)
                           | SUC j => VRelF sealed D j) k”),
 ("VRelF_index", “!sealed D. VRelF_index_statement sealed D”),
  ("VBody_partial", “!sealed D vr k w f0 f args0 args1.
    VBody sealed D vr k w (VPartial f0 args0) (VPartial f args1) <=>
    f0 = f /\ LIST_REL (VBody sealed D vr k w) args0 args1”),
  ("VBody_ground", “!sealed D vr k w v0 v.
    VBody sealed D vr k w v0 v ==> GVal w v0 v”),
  ("VRel_ground", “!sealed D. VRel_ground_statement sealed D”),
 ("SRel_with_ground",
   ``!D V1 w s0 s.
       (!a b. V1 w a b ==> GVal w a b) ==>
       SRel_with D V1 w s0 s ==> GStore w s0 s``),
  ("SRel_ground",
   ``!sealed D. SRel_ground_statement sealed D``),
  ("SRel_with_wf",
   ``!D V1 w s0 s. SRel_with D V1 w s0 s ==> wf_world w``),
  ("obs_top_throw",
   ``!sealed j w x s0 s.
       wf_world w ==> GStore w s0 s ==>
       ObsT sealed j w
         <|ctl := Throw x; kont := []; mem := s0|>
         <|ctl := Throw x; kont := []; mem := s|>``),
 ("obs_top_ret",
  “!sealed j w v0 v s0 s.
    buriJitKRef$wf_world w ==> buriJitKRef$GVal w v0 v ==> buriJitKRef$GStore w s0 s ==>
    buriJitKRef$ObsT sealed j w <|ctl := Ret v0; kont := []; mem := s0|>
                               <|ctl := Ret v; kont := []; mem := s|>”),
 ("KRel_top",
  “!sealed defs. buriJitKRef$KRel_top_statement sealed defs”),
 ("KRel_with_ext",
  “!sealed defs vr vr' j w k0 k1.
    (!i. i <= j ==> vr i = vr' i) ==>
    buriJitKRef$KRel_with sealed defs vr j w k0 k1 ==>
    buriJitKRef$KRel_with sealed defs vr' j w k0 k1”),
 ("ERel_with_ext",
  “!sealed defs vr vr' j w r0 e0 r e.
    (!i. i <= j ==> vr i = vr' i) ==>
    buriJitKRef$ERel_with sealed defs vr j w r0 e0 r e ==>
    buriJitKRef$ERel_with sealed defs vr' j w r0 e0 r e”),
 ("same_id_refl",
  “!n w rho. eok n rho ==> (!l. l < n ==> MEM (l,l) w) ==> same_id w rho rho”),
 ("Forall2_refl_env",
  “!Q R2 (rho:((num list) # value) list).
     EVERY (\p. Q (SND p)) rho ==> (!v. Q v ==> R2 v v) ==>
     LIST_REL (\p0 p. FST p0 = FST p /\ R2 (SND p0) (SND p)) rho rho”),
 ("vrefl",
  “!sealed D. fundamental_statement sealed D ==> D_wf sealed D ==>
     !v n k w. wf_world w ==> (!l. l < n ==> MEM (l,l) w) ==>
       vok n v ==> VRel sealed D k w v v”),
 ("store_refl_of_fundamental",
  “!sealed D. fundamental_statement sealed D ==> store_refl_statement sealed D”),
 ("fo_vok", “!n v. buriJitKRef$fo v ==> buriKLValue$vok n v”),
 ("lookup_In", “!x rho (v:value). buriKLValue$lookup x rho = SOME v ==> MEM (x,v) rho”),
 ("adequacy_of_fundamental", “!sealed D. buriJitKRef$fundamental_statement sealed D ==>
                                         buriJitKRef$adequacy_statement sealed D”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "Forall2_trans_gen" then 3 else 0)
 then print ("BURI_GOAL JitKRefGround.JitKRefGround." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKRefGround.JitKRefGround." goals;
val _ = export_theory();
