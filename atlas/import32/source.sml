val shHeadEq=Define ‘shHead (Cell a b)=a ∧ shHead _=Nil’;
val sc_patternEq=Define ‘
 (sc_pattern (Sym tag) = (if tag = 9 then T else F)) ∧
 (sc_pattern (Cell (Sym tag) (Cell _ Nil)) = (if tag = 8 then T else F)) ∧
 (sc_pattern (Cell (Sym tag) (Cell zA (Cell zB Nil))) = (if tag = 86 then ((sc_pattern zA) ∧ (sc_pattern zB)) else F)) ∧
 (sc_pattern _ = F)’;
val sc_patsEq=Define ‘
 (sc_pats Nil Nil = T) ∧
 (sc_pats (Cell _ zNs) (Cell zP zPs) = ((sc_pattern zP) ∧ (sc_pats zNs zPs))) ∧
 (sc_pats _ _ = F)’;
val sc_keyEq=Define ‘
 (sc_key (Cell (Cell zF (Cell zNs (Cell _ Nil))) zDs) (Cell zFAgain (Cell zPs Nil)) = (if zF = zFAgain then (sc_pats zNs zPs) else (sc_key zDs (Cell zFAgain (Cell zPs Nil))))) ∧
 (sc_key (Cell _ zDs) zK = (sc_key zDs zK)) ∧
 (sc_key _ _ = F)’;
val sc_historyEq=Define ‘
 (sc_history _ Nil = T) ∧
 (sc_history zP (Cell zK zH) = ((sc_key zP zK) ∧ (sc_history zP zH))) ∧
 (sc_history _ _ = F)’;
val sc_pathEq=Define ‘
 (sc_path Nil _ _ = Nil) ∧
 (sc_path (Cell _ _) zK Nil = (Cell zK Nil)) ∧
 (sc_path zP zK zH = (if ((LENGTH (argsK zH)) < (LENGTH (argsK zP))) then (Cell zK zH) else Nil))’;
val sc_edgesEq=Define ‘
 (sc_edges zY result = acalls [F;F;T;F;F] [zY;Nil;Nil] result)’;
val sc_coverEq=Define ‘
 (sc_cover Nil _ = T) ∧
 (sc_cover (Cell (Cell zK (Cell Nil Nil)) zTail) zKeys = ((MEM zK (argsK zKeys)) ∧ (sc_cover zTail zKeys))) ∧
 (sc_cover _ _ = F)’;
val sc_rowsEq=Define ‘
 (sc_rows _ _ _ Nil Nil Nil zSeen = zSeen) ∧
 (sc_rows zP zRoot zKeys (Cell (Cell zK (Cell zV (Cell zY Nil))) zRs) (Cell zC zDs) (Cell (Cell zKAgain (Cell zH Nil)) zWs) zSeen = (if zK = zKAgain then ((sc_key zP zK) ∧ (sc_history zP zH) ∧ acalls [F;F;F;T;T;F] [zP;zK;(sc_path zP zK zH)] (Cell zK (Cell zV (Cell zY (Cell zC Nil)))) ∧ (∃res. (sc_edges zY res) ∧ sc_cover res zKeys) ∧ (sc_rows zP zRoot zKeys zRs zDs zWs (zSeen ∨ ((zK = zRoot) ∧ (zH = Nil))))) else F)) ∧
 (sc_rows _ _ _ _ _ _ _ = F)’;
val sc_distinctEq=Define ‘
 (sc_distinct Nil = T) ∧
 (sc_distinct (Cell zK zKs) = ((¬(MEM zK (argsK zKs))) ∧ (sc_distinct zKs))) ∧
 (sc_distinct _ = F)’;
val sc_verifyEq=Define ‘
 (sc_verify zP zS zR zD zWs = (let zKeys = (enc (MAP shHead (argsK zWs))) in ((sc_distinct zKeys) ∧ (sc_rows zP (Cell (Sym 2) (Cell (Cell (Cell (Sym 8) (Cell zS Nil)) (Cell (Sym 9) Nil)) Nil)) zKeys zR zD zWs F))))’;
val exec_edgesEq=Define ‘
 (exec_edges fuel zY = (run onlineV3 fuel [F;F;T;F;F] [zY;Nil;Nil] unused))’;
val exec_rowsEq=Define ‘
 (exec_rows fuel _ _ _ Nil Nil Nil zSeen = zSeen) ∧
 (exec_rows fuel zP zRoot zKeys (Cell (Cell zK (Cell zV (Cell zY Nil))) zRs) (Cell zC zDs) (Cell (Cell zKAgain (Cell zH Nil)) zWs) zSeen = (if zK = zKAgain then ((sc_key zP zK) ∧ (sc_history zP zH) ∧ (run onlineV3 fuel [F;F;F;T;T;F] [zP;zK;(sc_path zP zK zH)] unused = ret (Cell zK (Cell zV (Cell zY (Cell zC Nil))))) ∧ (case (exec_edges fuel zY) of ([], OK res) => sc_cover res zKeys | _ => F) ∧ (exec_rows fuel zP zRoot zKeys zRs zDs zWs (zSeen ∨ ((zK = zRoot) ∧ (zH = Nil))))) else F)) ∧
 (exec_rows fuel _ _ _ _ _ _ _ = F)’;
val exec_verifyEq=Define ‘
 (exec_verify fuel zP zS zR zD zWs = (let zKeys = (enc (MAP shHead (argsK zWs))) in ((sc_distinct zKeys) ∧ (exec_rows fuel zP (Cell (Sym 2) (Cell (Cell (Cell (Sym 8) (Cell zS Nil)) (Cell (Sym 9) Nil)) Nil)) zKeys zR zD zWs F))))’;
