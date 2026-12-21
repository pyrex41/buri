(* A first null return rules out any successful first return, even if
   execution later revisits the same PC with a nonzero result. *)
val allocatorSizeFirstNullExcludesTrace021 = prove
 (``!st:riscv_state k steps.
     0 < k /\
     PC (FUNPOW Next k st) = GPR 1w st /\
     GPR 10w (FUNPOW Next k st) = 0w /\
     (!i. 0 < i /\ i < k ==>
       PC (FUNPOW Next i st) <> GPR 1w st) ==>
     ~allocatorSizeReturnTrace021 st steps``,
  rpt gen_tac >> strip_tac >> CCONTR_TAC >>
  fs [allocatorSizeReturnTrace021_def, allocatorSizeSuccess021_def] >>
  `steps < k \/ steps = k \/ k < steps` by decide_tac >>
  metis_tac []);

val allocatorSizeWordBelow021 = prove
 (``!v:word64. (w2n v < allocatorSizeLimit021) <=>
                    v <+ allocatorSizeLimitWord021``,
  simp [WORD_LO, allocatorSizeLimit021_def,
        allocatorSizeLimitWord021_def] >> EVAL_TAC);

local
 fun goal name = #2 (valOf (List.find (fn (n,_) => n = name) goals))
 fun derive failed bound count =
  let
    val premise = goal failed
    val target = goal bound
    val implication = prove(mk_imp (premise,target),
      DISCH_THEN (fn rejected =>
       rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
       PURE_REWRITE_TAC [allocatorSizeWordBelow021] >> CCONTR_TAC >>
       mp_tac (Q.SPECL [`m`,`ex`,`r`,`st`] rejected) >>
       impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
       PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
       DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
       mp_tac (Q.SPECL [`st`,count,`steps`] allocatorSizeFirstNullExcludesTrace021) >>
       impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
       DISCH_THEN (fn negative => first_assum (fn th => ACCEPT_TAC (MP (NOT_ELIM negative) th)))))
  in if null (hyp implication) andalso
        (Tag.isEmpty (Thm.tag implication) orelse Tag.isDisk (Thm.tag implication))
     then implication else raise Fail "unexpected dependency in success bound" end
in
 val existing_size_bound_if_rejected = derive
  "allocator_size_nonnull_oversize_returns_null"
  "allocator_size_existing_backing_success_bound" `38`
 val null_size_bound_if_rejected = derive
  "allocator_size_null_oversize_returns_null"
  "allocator_size_null_backing_success_bound" `35`
end;

(* The raw success bounds are open. Exercise each derivation under its
   exact premise without registering either conditional as a solved goal. *)
fun allocator_size_goal_named name =
  #2 (valOf (List.find (fn (n,_) => n = name) goals));

val allocator_size_raw_existing_goal =
  allocator_size_goal_named "allocator_size_existing_backing_success_bound";
val allocator_size_raw_null_goal =
  allocator_size_goal_named "allocator_size_null_backing_success_bound";
val allocator_size_existing_growth_goal =
  allocator_size_goal_named "allocator_size_existing_growth_request_bound";
val allocator_size_null_growth_goal =
  allocator_size_goal_named "allocator_size_null_fallback_or_growth_bound";

fun allocator_size_require_exact_raw expected raw =
  if aconv (concl raw) expected then raw
  else raise Fail "raw allocator size theorem does not match the approved goal";

fun allocator_size_existing_growth_from_raw raw0 =
 let
  val raw = allocator_size_require_exact_raw allocator_size_raw_existing_goal raw0
 in
  prove (allocator_size_existing_growth_goal,
   (rpt gen_tac >> strip_tac >>
    `r 11 = n2w (16 * cap)` by
      fs [allocatorSizeReceivedRequest021_def] >>
    `16 * cap < 2 ** 64` by
      (fs [vmRootResourceInvariant021_def] >> Omega.OMEGA_TAC) >>
    `w2n (r 11) = 16 * cap` by
      (fs [w2n_n2w,dimword_64,LESS_MOD]) >>
    `w2n (r 11) < allocatorSizeLimit021` by
      metis_tac [raw] >>
    fs []))
 end;

fun allocator_size_null_growth_from_raw raw0 =
 let
  val raw = allocator_size_require_exact_raw allocator_size_raw_null_goal raw0
 in
  prove (allocator_size_null_growth_goal,
   (rpt gen_tac >> strip_tac >>
    `r 11 = n2w request` by
      fs [allocatorSizeReceivedRequest021_def] >>
    `request < 2 ** 64` by
      (Cases_on `request = 512` >> fs [] >>
       fs [vmRootResourceInvariant021_def] >> Omega.OMEGA_TAC) >>
    `w2n (r 11) = request` by
      (fs [w2n_n2w,dimword_64,LESS_MOD]) >>
    `w2n (r 11) < allocatorSizeLimit021` by
      metis_tac [raw] >>
    fs []))
 end;

local
  fun check_bridge rejection raw target derive =
    let val th = derive (ASSUME raw)
    in
      case hyp th of
        [h] => if aconv h raw andalso aconv (concl th) target andalso
                   (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
               then let
                 val (oversize,_) = dest_imp (concl rejection)
                 val linked = MP (DISCH raw th) (UNDISCH rejection)
                 val result = DISCH oversize linked
               in
                 if null (hyp result) andalso aconv (concl result) (mk_imp(oversize,target))
                 then result else raise Fail "unexpected linked request premises"
               end
               else raise Fail "allocator request bridge mismatch"
      | _ => raise Fail "unexpected allocator request bridge assumptions"
    end
in
  val existing_request_if_rejected = check_bridge existing_size_bound_if_rejected
                       allocator_size_raw_existing_goal allocator_size_existing_growth_goal
                       allocator_size_existing_growth_from_raw
  val null_request_if_rejected = check_bridge null_size_bound_if_rejected
                       allocator_size_raw_null_goal allocator_size_null_growth_goal
                       allocator_size_null_growth_from_raw
end;
