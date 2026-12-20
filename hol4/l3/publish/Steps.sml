fun pubStep name addIns subIns =
 let fun step sub ins =
      let val (fetch,decoded) = pubFetch name sub ins
      in rpt gen_tac >> strip_tac >> imp_res_tac fetch >>
         fs [publishSite021_def,bareStateL3021_def,hostFrameL3021_def,entry_pc021_def] >>
         simp ([Next_def, LET_THM, clean_fields,decoded,Run_def,
                dfn'ADDI_def,dfn'AUIPC_def,dfn'JAL_def,branchTo_def,
                in32BitMode_def,curArch_def,architecture_def,combinTheory.UPDATE_def,
                write'GPR_def,quiet,changed,write_reg,timer_fields] @ updates) >>
         TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >>
              rw [] >> gvs [] >> metis_tac [n2w_w2n])
      end
 in solve name (Cases THENL [step T subIns,step F addIns]) end;

val compute_top = pubStep "compute_top" “0x02840693w:word32” “0x02840693w:word32”;
val selector = pubStep "selector" “0x4581w:word16” “0x4585w:word16”;
val link_pc = pubStep "link_pc" “0x917w:word32” “0x917w:word32”;
val link_add = pubStep "link_add" “0xc90913w:word32” “0xc90913w:word32”;
val primitive_jump = pubStep "primitive_jump" “0x86d2806fw:word32” “0x93c2806fw:word32”;
