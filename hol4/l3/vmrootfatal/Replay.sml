Definition storeLE021_def:
 storeLE021 (put:word8 -> 'a) (m:word64 -> 'a) a (v:word64) =
   (a =+ put ((7 >< 0) v))
   ((a + 1w =+ put ((15 >< 8) v))
   ((a + 2w =+ put ((23 >< 16) v))
   ((a + 3w =+ put ((31 >< 24) v))
   ((a + 4w =+ put ((39 >< 32) v))
   ((a + 5w =+ put ((47 >< 40) v))
   ((a + 6w =+ put ((55 >< 48) v))
   ((a + 7w =+ put ((63 >< 56) v)) m)))))))
End
Definition fatalBaseMap021_def:
 fatalBaseMap021 (a:word64) = ALOOKUP vmRootFatalBytes021 a
End
Definition fatalWitnessMem021_def:
 fatalWitnessMem021 =
   storeLE021 SOME (storeLE021 SOME fatalBaseMap021 0x61758w 0x70000w)
     0x70000w 0x80000w
End
Definition fatalWitnessState021_def:
 fatalWitnessState021 m pc =
  (ARB:riscv_state) with
    <| c_PC := K pc; c_NextFetch := K NONE; c_gpr := K (K 0w);
       c_MCSR := K ((MCSR ARB) with
         <| mtohost := 0w;
            mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
            mstatus := (MCSR ARB).mstatus with VM := 0w;
            mie := (MCSR ARB).mie with
              <| STIE := F; SSIE := F; HTIE := F; HSIE := F; MTIE := F; MSIE := F |> |>);
       MEM8 := THE o m |>
End
val _ = solve "vm_root_abort_witness"
 (map_every qexists_tac [`fatalBaseMap021`,`K T`,`K 0w`,`fatalWitnessState021 fatalBaseMap021 0x1114cw`] >>
  simp [vmRootFatalCode021_def,vmRootFatalBytes021_def,fatalBaseMap021_def,
        fatalWitnessState021_def,bareStateL3021_def,maskedL3021_def,
        PC_def,NextFetch_def,GPR_def,gpr_def,MCSR_def]);
val _ = solve "vm_root_fprintf_witness"
 (map_every qexists_tac [`fatalWitnessMem021`,`K T`,`K 0w`,
   `fatalWitnessState021 fatalWitnessMem021 0x1112aw`,`0x70000w`,`0x80000w`] >>
  simp [vmRootFatalCode021_def,vmRootFatalBytes021_def,fatalBaseMap021_def,
        fatalWitnessMem021_def,fatalWitnessState021_def,bareStateL3021_def,
        maskedL3021_def,PC_def,NextFetch_def,GPR_def,gpr_def,MCSR_def,
        readLE021_def,storeLE021_def,combinTheory.UPDATE_def,
        EVAL “readLE021 8 fatalWitnessMem021 0x61758w”,
        EVAL “readLE021 8 fatalWitnessMem021 0x70000w”]);
