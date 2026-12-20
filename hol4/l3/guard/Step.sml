(* Keep register projections abstract across the timer boundary. *)
fun projections update defs changed =
 let val fields = [“PC”, “Skip”, “NextFetch”, “λs. GPR r s”,
          “λs:riscv_state. s.procID”, “λs:riscv_state. s.MEM8”,
          “λs:riscv_state. s.done”, “λs:riscv_state. s.c_ExitCode”,
          “maskedL3021”, “MCSR”]
     val expose = [PC_def, Skip_def, NextFetch_def,GPR_def,gpr_def,
                   maskedL3021_def,MCSR_def]
     fun field f =
       let val l = beta_conv_or_id (mk_comb(f,update))
           val r = beta_conv_or_id (mk_comb(f,“s:riscv_state”))
       in prove(mk_eq(l,r),simp (defs @ expose @ [LET_THM]))
       end
     and beta_conv_or_id tm = if is_abs (rator tm) then rhs (concl (BETA_CONV tm)) else tm
 in map field (filter (fn f => not (exists (aconv f) changed)) fields) end;

val updates =
 projections “tickClock () s” [tickClock_def] [] @
 projections “incrInstret () s” [incrInstret_def] [] @
 projections “write'PC a s” [write'PC_def] [“PC”] @
 projections “write'NextFetch v s” [write'NextFetch_def] [“NextFetch”] @
 projections “write'gpr (a,n) s” [write'gpr_def] [“λs. GPR r s”];

val changed = prove(
 “(!s a. PC (write'PC a s) = a) /\
  (!s v. NextFetch (write'NextFetch v s) = v) /\
  (!s r. GPR r (write'gpr (2w,6w) s) = if r = 6w then 2w else GPR r s)”,
 simp [PC_def,write'PC_def,NextFetch_def,write'NextFetch_def,
       GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def] >>
 rw [] >> gvs []);

val li = solve "entry_li"
 (rpt gen_tac >> strip_tac >> imp_res_tac entry_fetch >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  simp ([Next_def, LET_THM, clean_fields, EVAL “DecodeRVC 0x4309w”,
         Run_def,dfn'ADDI_def,write'GPR_def,quiet,changed,timer_fields,
         countRegsL3021_def] @ updates) >>
  rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val beq = solve "entry_beq"
 (rpt gen_tac >> strip_tac >> imp_res_tac guard_fetch >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  Cases_on `regs 12 = regs 6` >>
  simp ([Next_def, LET_THM, clean_fields, EVAL “Decode 0x660463w”,
         Run_def,dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,
         branchTo_def,quiet,changed,timer_fields] @ updates));

val pair = solve "arity_pair"
 (rpt gen_tac >> strip_tac >>
  drule_all li >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`m`,`ex`,`countRegsL3021 regs`,`Next st`] beq) >>
  simp [countRegsL3021_def] >> strip_tac >>
  fs [hostFrameL3021_def]);

val _ = solve "arity_wrong"
 (rpt gen_tac >> strip_tac >> drule_all pair >> simp [] >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`m`,`ex`,`Next (Next st)`] checked_bare_jal) >>
  fs [bareBlockL3021_def,bareStateL3021_def] >> metis_tac []);
