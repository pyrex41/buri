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
  fun check_bridge raw target derive =
    let val th = derive (ASSUME raw)
    in
      case hyp th of
        [h] => if aconv h raw andalso aconv (concl th) target andalso
                   (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
               then () else raise Fail "allocator request bridge mismatch"
      | _ => raise Fail "unexpected allocator request bridge assumptions"
    end
in
  val _ = check_bridge allocator_size_raw_existing_goal allocator_size_existing_growth_goal
                       allocator_size_existing_growth_from_raw
  val _ = check_bridge allocator_size_raw_null_goal allocator_size_null_growth_goal
                       allocator_size_null_growth_from_raw
end;
