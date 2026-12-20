val locked_projection_slices = solve "locked_projection_slices" EVAL_TAC;

local
 val ss = srw_ss() ++ WORD_GROUND_ss
 fun components h =
   let
     val (len,frame,quiet,root,install) = case CONJUNCTS h of
         [l,f,q,r,s] => (l,f,q,r,s)
       | _ => raise Fail "unexpected installation premises"
     val fetch = CONJUNCT2 (REWRITE_RULE [raiseInstall021_def] install)
     fun atIndex i =
       let
         val (slice,j) = if i < 20 then (frame,i) else if i < 40 then (quiet,i-20) else (root,i-40)
         fun num n = numSyntax.mk_numeral (Arbnum.fromInt n)
         val byte = AP_TERM (mk_comb(inst [Type.alpha |-> “:word8”] (prim_mk_const {Thy="list",Name="EL"}),num j)) slice
         val value = SIMP_RULE ss [EL_TAKE,EL_DROP,len,raiseFrameBytes021_def,
                         raiseQuietBytes021_def,raiseRootBytes021_def] byte
         val step = SIMP_RULE ss [raiseProjectionBase021_def,value] (SPEC (num i) fetch)
       in step end
   in simp (raiseFrameCode021_def::raiseQuietCode021_def::raiseRootCode021_def::
       raiseFrameBytes021_def::raiseQuietBytes021_def::raiseRootBytes021_def::
       List.tabulate(52,atIndex)) end
in
 val projection_slices_and_install_imply_components =
   solve "projection_slices_and_install_imply_components"
      (rpt gen_tac >> disch_then components)
end;

val projection_install = prove(
 “!xs. LENGTH xs = 278 ==>
    raiseInstall021 xs (raiseProjectionMem021 xs) raiseProjectionExec021”,
 simp [raiseInstall021_def,raiseProjectionMem021_def,raiseProjectionExec021_def,
       w2n_n2w,dimword_64] >>
 rpt strip_tac >>
 `i MOD 18446744073709551616 = i` by (irule LESS_MOD >> decide_tac) >>
 simp []);

val arbitrary_projection_counterexample = solve "arbitrary_projection_counterexample"
 (conj_tac >- (irule projection_install >> EVAL_TAC) >> EVAL_TAC);

val locked_install_implies_components = solve "locked_install_implies_components"
 (rpt gen_tac >> strip_tac >>
  match_mp_tac (SPEC “raiseWithProjection021” projection_slices_and_install_imply_components) >>
  simp [locked_projection_slices]);

val locked_projection_nonvacuity = solve "locked_projection_nonvacuity"
 (conj_tac >- (irule projection_install >> simp [locked_projection_slices]) >>
  irule locked_install_implies_components >>
  irule projection_install >> simp [locked_projection_slices]);
