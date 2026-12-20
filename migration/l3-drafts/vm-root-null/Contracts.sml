(* vm_root captured halfword branch sites. 0xc51d is C.BEQZ x10,+0x2e;
   0xcd19 is C.BEQZ x10,+0x1e. Exact bytes are supplied per site. *)
Definition vmRootBranchA021_def:
 vmRootBranchA021 (m:word64 -> word8 option) (ex:word64 -> bool) <=>
   m 0x110fcw = SOME 0x1dw /\ ex 0x110fcw /\
   m 0x110fdw = SOME 0xc5w /\ ex 0x110fdw
End
Definition vmRootBranchB021_def:
 vmRootBranchB021 (m:word64 -> word8 option) (ex:word64 -> bool) <=>
   m 0x1110cw = SOME 0x19w /\ ex 0x1110cw /\
   m 0x1110dw = SOME 0xcdw /\ ex 0x1110dw
End

val goals = [
 ("vm_root_branch_a", “!m ex regs st.
   vmRootBranchA021 m ex /\ bareStateL3021 m regs 0x110fcw st ==>
   bareStateL3021 m regs (if regs 10 = 0w then 0x1112aw else 0x110few) (Next st) /\
   hostFrameL3021 st (Next st)” ),
 ("vm_root_branch_b", “!m ex regs st.
   vmRootBranchB021 m ex /\ bareStateL3021 m regs 0x1110cw st ==>
   bareStateL3021 m regs (if regs 10 = 0w then 0x1112aw else 0x1110ew) (Next st) /\
   hostFrameL3021 st (Next st)” ),
 ("vm_root_branch_a_witness_taken", “?m ex regs st.
   vmRootBranchA021 m ex /\ bareStateL3021 m regs 0x110fcw st /\ regs 10 = 0w /\
   PC (Next st) = 0x1112aw” ),
 ("vm_root_branch_a_witness_fallthrough", “?m ex regs st.
   vmRootBranchA021 m ex /\ bareStateL3021 m regs 0x110fcw st /\ regs 10 <> 0w /\
   PC (Next st) = 0x110few” ),
 ("vm_root_branch_b_witness_taken", “?m ex regs st.
   vmRootBranchB021 m ex /\ bareStateL3021 m regs 0x1110cw st /\ regs 10 = 0w /\
   PC (Next st) = 0x1112aw” ),
 ("vm_root_branch_b_witness_fallthrough", “?m ex regs st.
   vmRootBranchB021 m ex /\ bareStateL3021 m regs 0x1110cw st /\ regs 10 <> 0w /\
   PC (Next st) = 0x1110ew” )
];
