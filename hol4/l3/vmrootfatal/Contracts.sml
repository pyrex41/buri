(* Byte-bound obligations only. The call entries are modeled independently;
   no behavior of fprintf or abort is included. *)
Definition vmRootFatalBytes021_def:
 vmRootFatalBytes021 : (word64 # word8) list =
 [(0x1112aw,0x17w);(0x1112bw,0x05w);(0x1112cw,0x05w);(0x1112dw,0x00w);
  (0x1112ew,0x03w);(0x1112fw,0x35w);(0x11130w,0xe5w);(0x11131w,0x62w);
  (0x11132w,0x08w);(0x11133w,0x61w);
  (0x11134w,0x97w);(0x11135w,0xc5w);(0x11136w,0x04w);(0x11137w,0x00w);
  (0x11138w,0x93w);(0x11139w,0x85w);(0x1113aw,0x25w);(0x1113bw,0xbew);
  (0x1113cw,0x17w);(0x1113dw,0xa6w);(0x1113ew,0x04w);(0x1113fw,0x00w);
  (0x11140w,0x13w);(0x11141w,0x06w);(0x11142w,0x46w);(0x11143w,0xedw);
  (0x11144w,0x97w);(0x11145w,0xe0w);(0x11146w,0x03w);(0x11147w,0x00w);
  (0x11148w,0xe7w);(0x11149w,0x80w);(0x1114aw,0xc0w);(0x1114bw,0x5cw);
  (0x1114cw,0x97w);(0x1114dw,0xc0w);(0x1114ew,0x03w);(0x1114fw,0x00w);
  (0x11150w,0xe7w);(0x11151w,0x80w);(0x11152w,0xc0w);(0x11153w,0x9aw)]
End
Definition vmRootFatalCode021_def:
 vmRootFatalCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootFatalBytes021
End

(* The stream pointer is loaded from the global cell at 0x61758 and then
   dereferenced at [p]. Format and variadic pointers are computed by AUIPC/ADDI.
   Both indirect calls use x1 as JALR base. *)
val goals = [
 ("vm_root_fprintf_segment", “!m ex regs st p stream.
   vmRootFatalCode021 m ex /\ bareStateL3021 m regs 0x1112aw st /\
   readLE021 8 m 0x61758w = SOME p /\ readLE021 8 m p = SOME stream ==>
   bareStateL3021 m ((1 =+ 0x1114cw)
     ((12 =+ 0x5b010w) ((11 =+ 0x5cd16w) ((10 =+ stream) regs))))
     0x4f710w (FUNPOW Next 9 st) /\
   GPR 10w (FUNPOW Next 9 st) = stream /\
   GPR 11w (FUNPOW Next 9 st) = 0x5cd16w /\
   GPR 12w (FUNPOW Next 9 st) = 0x5b010w /\
   GPR 1w (FUNPOW Next 9 st) = 0x1114cw /\
   hostFrameL3021 st (FUNPOW Next 9 st)” ),
 ("vm_root_abort_segment", “!m ex regs st.
   vmRootFatalCode021 m ex /\ bareStateL3021 m regs 0x1114cw st ==>
   bareStateL3021 m ((1 =+ 0x11154w) regs) 0x4caf8w (Next (Next st)) /\
   GPR 1w (Next (Next st)) = 0x11154w /\ hostFrameL3021 st (Next (Next st))” ),
 ("vm_root_fprintf_witness", “?m ex regs st p stream.
   vmRootFatalCode021 m ex /\ bareStateL3021 m regs 0x1112aw st /\
   readLE021 8 m 0x61758w = SOME p /\ readLE021 8 m p = SOME stream” ),
 ("vm_root_abort_witness", “?m ex regs st.
   vmRootFatalCode021 m ex /\ bareStateL3021 m regs 0x1114cw st” )
];
