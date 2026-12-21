val realloc_reject_jump = prove(
 “!m regs st. m 0x4e226w = SOME 0x2dw /\ m 0x4e227w = SOME 0xaew /\
   bareStateL3021 m regs 0x4e226w st ==>
   bareStateL3021 m regs 0x4e560w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (errnoFetch “0x4e226w:word64” “0x4e227w:word64”
             “0x2dw:word8” “0xaew:word8” “Half 0xae2dw” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0xae2dw”,Run_def,dfn'JAL_def,
        in32BitMode_def,curArch_def,architecture_def,branchTo_def,
        write'GPR_def,quiet,changed,timer_fields] @ updates));

fun restoreStep (pcn,bitsn,dn,offn) =
 let fun w n b = wordsSyntax.mk_word (Arbnum.fromInt n,Arbnum.fromInt b)
     val pc = w pcn 64 and pc1 = w (pcn+1) 64 and npc = w (pcn+2) 64
     val bits = w bitsn 16 and lo = w (bitsn mod 256) 8 and hi = w (bitsn div 256) 8
     val d = w dn 5 and idx = numSyntax.term_of_int dn
     val off = w offn 64 and imm = w offn 12
     val addr = “(regs:num -> word64) 2 + ^off”
 in prove(
 “!m regs st v. m ^pc = SOME ^lo /\ m ^pc1 = SOME ^hi /\
    ^addr && 7w = 0w /\ readLE021 8 (λp. SOME (st.MEM8 p)) ^addr = SOME v /\
    bareStateL3021 m regs ^pc st ==>
    bareStateL3021 m ((^idx =+ v) regs) ^npc (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (errnoFetch pc pc1 lo hi “Half ^bits” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (SPECL [“s:riscv_state”,“2w:word5”,imm,d,addr,“v:word64”] ld_frame) >>
 impl_tac >- (simp [] >> conj_tac >- (irule align_bits >> simp []) >>
              mp_tac (SPECL [“λp. SOME ((st:riscv_state).MEM8 p)”,addr,“v:word64”,“s:riscv_state”] alignedReadL3021) >>
              simp []) >> strip_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^bits”,Run_def,
        asSImm12_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >>
 metis_tac [n2w_w2n])
 end;
local
  (* Discharge the two fetch premises by exact term matching against
     the executable bytes projected from allocatorSizeFullCode021. *)
  val premise = lhs (concl (SPEC_ALL allocatorSizeFullCode021_def))
  fun bytes th = CONJUNCTS (UNDISCH (SPEC_ALL th))
  fun bindCode bytes th =
    let val t = SPEC_ALL th
        val (b1,rest) = dest_conj (fst (dest_imp (concl t)))
        val (b2,data) = dest_conj rest
        val facts = List.concat (map CONJUNCTS bytes)
        fun get b = case List.find (fn h => aconv b (concl h)) facts of
            SOME h => h | NONE => raise Fail "allocator restore encoding mismatch"
        val pre = mk_conj(premise,data)
        val stepTh = MP t (CONJ (get b1) (CONJ (get b2) (ASSUME data)))
        val result = GEN_ALL (DISCH pre (PROVE_HYP (CONJUNCT1 (ASSUME pre))
                       (PROVE_HYP (CONJUNCT2 (ASSUME pre)) stepTh)))
    in if null (hyp result) andalso
       (Tag.isEmpty (Thm.tag result) orelse Tag.isDisk (Thm.tag result))
       then result else raise Fail "unexpected restore dependency" end
  fun restores bytes base frame bits =
    List.tabulate (length bits, fn i =>
      bindCode bytes (restoreStep (base+2*i,List.nth(bits,i),List.nth([1,8,9,18,19,20,21,22,23],i),
                                   frame-8*(i+1))))
in
val realloc_full_jump = bindCode (bytes realloc_jump_bytes) realloc_reject_jump;
val malloc_restore_steps = restores (bytes malloc_restore_bytes) 0x4d676 64
  [0x70e2,0x7442,0x74a2,0x7902,0x69e2,0x6a42,0x6aa2];
val realloc_restore_steps = restores (bytes realloc_restore_bytes) 0x4e560 80
  [0x60a6,0x6406,0x74e2,0x7942,0x79a2,0x7a02,0x6ae2,0x6b42,0x6ba2];
end;

val restore_frame_trans = prove(
 “!x y z. hostFrameL3021 x y /\ hostFrameL3021 y z ==> hostFrameL3021 x z”,
 simp [hostFrameL3021_def]);
val restore_mem = prove(
 “!x y. hostFrameL3021 x y ==> y.MEM8 = x.MEM8”,
 simp [hostFrameL3021_def]);
val restore_pc = prove(
 “!m r pc st. bareStateL3021 m r pc st ==> PC st = pc”,
 simp [bareStateL3021_def]);
fun chainRestores steps =
 let fun split t =
       let val (code,data) = dest_conj (fst (dest_imp (concl t)))
           val (aligned,rd) = dest_conj data
           val (read,state) = dest_conj rd
       in (code,mk_conj(aligned,read),state) end
     val (code,_,entry) = split (SPEC_ALL (hd steps))
     fun walk _ [] state frame prem pcs =
         let val input = list_mk_conj (code::entry::rev prem)
             val result = LIST_CONJ (rev pcs @ [state,valOf frame])
         in GEN_ALL (DISCH input (foldl (fn (h,t) => PROVE_HYP h t) result
              (CONJUNCTS (ASSUME input)))) end
       | walk i (th::ts) state frame prem pcs =
         let val gen = SPEC_ALL th
             val (_,_,pat) = split gen
             val inst = INST (fst (match_term pat (concl state))) gen
             val step = INST [“v:word64” |-> mk_var("saved" ^ Int.toString i, “:word64”)] inst
             val (_,raw,_) = split step
             val rules = case frame of NONE => [] | SOME f => [MATCH_MP restore_mem f]
             val eq = SIMP_CONV (srw_ss()) (combinTheory.UPDATE_APPLY::rules) raw
             val cond = rhs (concl eq)
             val data = EQ_MP (SYM eq) (CONJ (ASSUME (fst (dest_conj cond))) (ASSUME (snd (dest_conj cond))))
             val post = MP step (CONJ (ASSUME code)
                        (CONJ (CONJUNCT1 data) (CONJ (CONJUNCT2 data) state)))
             val (next,f) = CONJ_PAIR post
             val total = case frame of NONE => f
                       | SOME prev => MATCH_MP restore_frame_trans (CONJ prev f)
         in walk (i+1) ts next (SOME total) (cond::prem) (MATCH_MP restore_pc next::pcs) end
     val result = walk 0 steps (ASSUME entry) NONE [] []
 in if null (hyp result) andalso (Tag.isEmpty (Thm.tag result) orelse Tag.isDisk (Thm.tag result))
    then result else raise Fail "unexpected stack restore assumptions" end;
val malloc_restore_path = chainRestores malloc_restore_steps;
val realloc_restore_path = chainRestores realloc_restore_steps;
