(* Exact 148-byte vm_root ELF projection from migration/rv64-root.json.
   ELF revision 264d552e81bbd81e7005620435379cd84c62cadd; SHA256 7756feec9110d103e0c5eff7630148c85be5c3fac4d72d3052f5082d226dcb1b. *)
Definition vmRootImageBytes021_def:
 vmRootImageBytes021 : word8 list =
  [   0x01w;0x11w;0x06w;0xecw;0x22w;0xe8w;0x26w;0xe4w;0x4aw;0xe0w;0x2aw;0x84w;
   0x83w;0x36w;0x05w;0x14w;0x03w;0x37w;0x85w;0x14w;0x03w;0x35w;0x85w;0x13w;
   0x13w;0x86w;0x16w;0x00w;0x2ew;0x89w;0x63w;0x77w;0xc7w;0x02w;0x19w;0xe3w;
   0x13w;0x07w;0x00w;0x04w;0xbaw;0x84w;0x06w;0x07w;0xe3w;0xeew;0xc4w;0xfew;
   0x93w;0x95w;0x34w;0x00w;0x97w;0xd0w;0x03w;0x00w;0xe7w;0x80w;0xa0w;0x0fw;
   0x1dw;0xc5w;0x83w;0x36w;0x04w;0x14w;0x23w;0x34w;0x94w;0x14w;0x13w;0x86w;
   0x16w;0x00w;0x11w;0xa0w;0x19w;0xcdw;0x23w;0x3cw;0xa4w;0x12w;0x23w;0x30w;
   0xc4w;0x14w;0x8ew;0x06w;0x36w;0x95w;0x23w;0x30w;0x25w;0x01w;0xe2w;0x60w;
   0x42w;0x64w;0xa2w;0x64w;0x02w;0x69w;0x05w;0x61w;0x82w;0x80w;0x17w;0x05w;
   0x05w;0x00w;0x03w;0x35w;0xe5w;0x62w;0x08w;0x61w;0x97w;0xc5w;0x04w;0x00w;
   0x93w;0x85w;0x25w;0xbew;0x17w;0xa6w;0x04w;0x00w;0x13w;0x06w;0x46w;0xedw;
   0x97w;0xe0w;0x03w;0x00w;0xe7w;0x80w;0xc0w;0x5cw;0x97w;0xc0w;0x03w;0x00w;
   0xe7w;0x80w;0xc0w;0x9aw]
End

Definition vmRootImageBase021_def:
 vmRootImageBase021 = 0x110c0w:word64
End

Definition vmRootInstall021_def:
 vmRootInstall021 (m:word64 -> word8 option) (ex:word64 -> bool) <=>
   LENGTH vmRootImageBytes021 = 148 /\
   !i. i < 148 ==>
     m (vmRootImageBase021 + n2w i) = SOME (EL i vmRootImageBytes021) /\
     ex (vmRootImageBase021 + n2w i)
End

Definition vmRootImageMem021_def:
 vmRootImageMem021 (p:word64) =
   if w2n (p - vmRootImageBase021) < 148 then
     SOME (EL (w2n (p - vmRootImageBase021)) vmRootImageBytes021)
   else NONE
End

Definition vmRootImageExec021_def:
 vmRootImageExec021 (p:word64) <=> w2n (p - vmRootImageBase021) < 148
End

Definition vmRootNullCode021_def:
 vmRootNullCode021 m ex <=> vmRootBranchA021 m ex /\ vmRootBranchB021 m ex
End

val goals = [
 ("vm_root_image_shape", “LENGTH vmRootImageBytes021 = 148 /\
   TAKE 12 vmRootImageBytes021 = MAP SND vmRootFrameBytes021 /\
   TAKE 12 (DROP 12 vmRootImageBytes021) = MAP SND vmRootFieldsBytes021 /\
   TAKE 10 (DROP 24 vmRootImageBytes021) = MAP SND vmRootCapacityBytes021 /\
   TAKE 12 (DROP 48 vmRootImageBytes021) = MAP SND vmRootBytes021 /\
   TAKE 2 (DROP 60 vmRootImageBytes021) = [0x1dw;0xc5w] /\
   TAKE 2 (DROP 76 vmRootImageBytes021) = [0x19w;0xcdw] /\
   TAKE 12 (DROP 94 vmRootImageBytes021) = MAP SND vmRootReturnBytes021”),
 ("vm_root_install_implies_six", “!m ex. vmRootInstall021 m ex ==>
   vmRootFrameCode021 m ex /\ vmRootFieldsCode021 m ex /\
   vmRootCapacityCode021 m ex /\ vmRootNullCode021 m ex /\
   vmRootCode021 m ex /\ vmRootReturnCode021 m ex”),
 ("vm_root_image_witness", “vmRootInstall021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootFrameCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootFieldsCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootCapacityCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootNullCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootCode021 vmRootImageMem021 vmRootImageExec021 /\
   vmRootReturnCode021 vmRootImageMem021 vmRootImageExec021”)
];
