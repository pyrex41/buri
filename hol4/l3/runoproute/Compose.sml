val op_route = solve "op_route"
 (rpt gen_tac >> strip_tac >>
  Cases_on `regs 14 = 2w` >> Cases_on `regs 14 = 1w` >>
  fs [LET_THM,runOpRouteCount021_def,runOpRoutePC021_def] >>
  TRY (drule_all route_mul >> strip_tac) >> gvs [] >>
  TRY (drule_all route_li >> strip_tac) >> gvs [] >>
  TRY (drule_all route_sub >> strip_tac) >> gvs [combinTheory.UPDATE_APPLY] >>
  TRY (drule_all route_add >> strip_tac) >> gvs [combinTheory.UPDATE_APPLY] >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“4”,“3”,“2”,“1”]) >>
  gvs [hostFrameL3021_def,combinTheory.UPDATE_APPLY]);

val _ = solve "op_route_arithmetic"
 (Cases >> rpt gen_tac >> strip_tac >> drule_all op_route >>
  fs [LET_THM,runOpRouteCount021_def,runOpRoutePC021_def]);
