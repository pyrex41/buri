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
