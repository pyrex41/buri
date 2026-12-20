(* Independent ground controls for memory faults and byte order. *)
val controls = [
  (* A proposed stronger result preserving arbitrary input x0 was false. *)
  ("zero_normalization", “case countTransfer021 F
       (ALOOKUP (jumpBytes021 F ++ bytesAdd021)) (K T)
       (λi. if i = 0 then 1w else 0w) of
       NONE => F | SOME (pc,post) => pc = 0x661c2w /\ post 0 = 0w /\ post 6 = 2w”),
  ("odd_pc", “fetchBytes021 (ALOOKUP bytesAdd021) (K T) 0x13d831w = NONE”),
  ("missing_high", “fetchBytes021 (λa. if a = 0x13d835w then NONE else ALOOKUP bytesAdd021 a)
                     (K T) 0x13d832w = NONE”),
  ("no_execute", “fetchBytes021 (ALOOKUP bytesAdd021) (λa. a <> 0x13d834w) 0x13d832w = NONE”),
  ("compressed", “fetchBytes021 (ALOOKUP bytesAdd021) (λa. a <+ 0x13d832w) 0x13d830w =
                    SOME 0x4309w”),
  ("gap", “fetchBytes021 (ALOOKUP bytesAdd021) (K T) 0x13d836w = NONE”),
  ("unsupported_length", “fetchBytes021 (K (SOME 255w)) (K T) 0w = NONE”),
  ("byte_order", “readLE021 8 (λa. SOME (w2w a)) 0w = SOME 0x0706050403020100w”),
  ("changed_entry", “~installed021 F
      (λa. if a = 0x13d830w then SOME 8w else ALOOKUP bytesAdd021 a) (K T)”)
];
val _ = List.app (fn (id,tm) =>
 let val th = EVAL tm in
   if null (hyp th) andalso aconv (lhs (concl th)) tm andalso aconv (rhs (concl th)) T
   then print ("BURI_INSTALLED_CONTROL " ^ id ^ "\n") else raise Fail id
 end) controls;
