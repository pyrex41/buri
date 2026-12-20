Definition raiseProjectionBase021_def:
 raiseProjectionBase021 = 0x1c500w:word64
End

Definition raiseInstall021_def:
 raiseInstall021 (projection:word8 list) (m:word64 -> word8 option) ex <=>
   LENGTH projection = 278 /\
   !i. i < 278 ==>
     m (raiseProjectionBase021 + n2w i) = SOME (EL i projection) /\
     ex (raiseProjectionBase021 + n2w i)
End

Definition raiseProjectionMem021_def:
 raiseProjectionMem021 (projection:word8 list) (p:word64) =
   if w2n (p - raiseProjectionBase021) < LENGTH projection then
     SOME (EL (w2n (p - raiseProjectionBase021)) projection)
   else NONE
End

Definition raiseProjectionExec021_def:
 raiseProjectionExec021 (p:word64) <=>
   w2n (p - raiseProjectionBase021) < 278
End

Definition zeroRaiseProjection021_def:
 zeroRaiseProjection021 : word8 list = REPLICATE 278 0w
End

val goals = [
 ("locked_projection_slices", “
   LENGTH raiseWithProjection021 = 278 /\
   TAKE 20 raiseWithProjection021 = MAP SND raiseFrameBytes021 /\
   TAKE 20 (DROP 20 raiseWithProjection021) = MAP SND raiseQuietBytes021 /\
   TAKE 12 (DROP 40 raiseWithProjection021) = MAP SND raiseRootBytes021”),
 ("projection_slices_and_install_imply_components", “!projection m ex.
   LENGTH projection = 278 /\
   TAKE 20 projection = MAP SND raiseFrameBytes021 /\
   TAKE 20 (DROP 20 projection) = MAP SND raiseQuietBytes021 /\
   TAKE 12 (DROP 40 projection) = MAP SND raiseRootBytes021 /\
   raiseInstall021 projection m ex ==>
   raiseFrameCode021 m ex /\ raiseQuietCode021 m ex /\ raiseRootCode021 m ex”),
 ("arbitrary_projection_counterexample", “
   raiseInstall021 zeroRaiseProjection021
      (raiseProjectionMem021 zeroRaiseProjection021)
      raiseProjectionExec021 /\
   ~(raiseFrameCode021 (raiseProjectionMem021 zeroRaiseProjection021) raiseProjectionExec021 /\
     raiseQuietCode021 (raiseProjectionMem021 zeroRaiseProjection021) raiseProjectionExec021 /\
     raiseRootCode021 (raiseProjectionMem021 zeroRaiseProjection021) raiseProjectionExec021)”),
 ("locked_install_implies_components", “!m ex.
   raiseInstall021 raiseWithProjection021 m ex ==>
   raiseFrameCode021 m ex /\ raiseQuietCode021 m ex /\ raiseRootCode021 m ex”),
 ("locked_projection_nonvacuity", “
   raiseInstall021 raiseWithProjection021
      (raiseProjectionMem021 raiseWithProjection021)
      raiseProjectionExec021 /\
   raiseFrameCode021 (raiseProjectionMem021 raiseWithProjection021) raiseProjectionExec021 /\
   raiseQuietCode021 (raiseProjectionMem021 raiseWithProjection021) raiseProjectionExec021 /\
   raiseRootCode021 (raiseProjectionMem021 raiseWithProjection021) raiseProjectionExec021”)
];
