local
  val mem = “λb:word64. λa:word64.
     if a = 256w then SOME (w2w b:word8)
     else if a = 97w then SOME 1w
     else if w2n a < 104 then SOME 0w
     else ALOOKUP raiseQuietBytes021 a”
  val regs = “λr:num. if r = 10 then 1w else 0w:word64”
in
 val raise_quiet_nonempty_witness = solve "raise_quiet_nonempty_witness"
  (gen_tac >> strip_tac >>
   map_every qexists_tac [`^regs`,`0w`,`256w`,`^mem fpbyte`,`K T`] >>
   strip_assume_tac (Q.SPECL [`^mem fpbyte`,`^regs`,`0x1c514w`] raise_quiet_state) >>
   qexists_tac `st` >> ASM_REWRITE_TAC [] >>
   EVAL_TAC >> qpat_x_assum `w2n fpbyte < 256` mp_tac >>
   ONCE_REWRITE_TAC [GSYM (EVAL “w2n (256w:word64)”)] >> PURE_REWRITE_TAC [GSYM WORD_LO] >>
   blastLib.BBLAST_TAC)
end;
