open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriWireTheory buriEncoderTheory buriEncoderNamesTheory
     buriEncoderFrontendTheory buriObservedEncoderTheory;
val _ = new_theory "buriSealed";

Definition sealed_primitives_def:
 sealed_primitives = MAP buriEncoder$ws
 ["eqv?";"equal?";"null?";"pair?";"car";"cdr";
 "+";"-";"*";"/";">=";"<";"string-append";"string-ref";"string";"substring";
 "string-length";"char->integer";"integer?";"exact?";"number?";
 "floor";"boolean?";"symbol?";"symbol->string";"number->string";"error"]
End
Definition sealed_member_def:
 sealed_member (s:wstr) xs = EXISTS ($= s) xs
End
Definition sealed_names_def:
 (sealed_names [] = SOME []) /\
 (sealed_names (FSym s::xs) = OPTION_MAP (CONS s) (sealed_names xs)) /\
 (sealed_names _ = NONE)
End
Definition sealed_join_def:
 sealed_join (a:wstr list option) b =
 case (a,b) of (SOME x,SOME y) => SOME (x ++ y) | _ => NONE
End
Definition sealed_bindings_def:
 (sealed_bindings [] = SOME []) /\
 (sealed_bindings (x::xs) = case (elements x,sealed_bindings xs) of
    (SOME [FSym s;e],SOME bs) => SOME ((s,e)::bs) | _ => NONE)
End

(* The local traversals take the preceding fuel level as an argument. *)
Definition sealed_many_def:
 sealed_many visit sc xs = FOLDR sealed_join (SOME []) (MAP (visit sc) xs)
End
Definition sealed_seq_def:
 (sealed_seq visit body [] sc = visit sc body) /\
 (sealed_seq visit body ((s,x)::ps) sc =
   sealed_join (visit sc x) (sealed_seq visit body ps (s::sc)))
End
Definition sealed_each_def:
 (sealed_each visit sc [] = SOME []) /\
 (sealed_each visit sc ((s,x)::ps) = case elements x of
    SOME [FSym k;_;_] => if k = buriEncoder$ws "lambda" then
       sealed_join (visit sc x) (sealed_each visit sc ps) else NONE
  | _ => NONE)
End
Definition sealed_form_def:
 sealed_form visit sc k xs =
 if k = buriEncoder$ws "quote" then (if LENGTH xs = 1 then SOME [] else NONE)
 else if k = buriEncoder$ws "lambda" then
   (case xs of [args;body] => (case elements args of
      SOME ys => (case sealed_names ys of SOME ns => visit (ns ++ sc) body | _ => NONE)
    | _ => NONE) | _ => NONE)
 else if sealed_member k (MAP buriEncoder$ws ["let";"let*";"letrec"]) then
   (case xs of [bs;body] => (case elements bs of
      SOME ys => (case sealed_bindings ys of
        SOME ps => (let inner = MAP FST ps ++ sc in
          if k = buriEncoder$ws "let" then
            sealed_join (sealed_many visit sc (MAP SND ps)) (visit inner body)
          else if k = buriEncoder$ws "let*" then sealed_seq visit body ps sc
          else sealed_join (sealed_each visit inner ps) (visit inner body))
      | _ => NONE)
    | _ => NONE) | _ => NONE)
 else if k = buriEncoder$ws "if" then (if LENGTH xs = 3 then sealed_many visit sc xs else NONE)
 else if sealed_member k (MAP buriEncoder$ws ["and";"or"]) then sealed_many visit sc xs
 else if sealed_member k (MAP buriEncoder$ws ["set!";"define"]) then NONE
 else sealed_many visit sc (FSym k::xs)
End
Definition sealed_refs_def:
 (sealed_refs 0 = (\sc e. NONE)) /\
 (sealed_refs (SUC n) = (\sc e. case e of
    FNum _ => SOME [] | FText _ => SOME []
  | FSym s => SOME (if sealed_member s sc then [] else [s])
  | _ => (case elements e of SOME (FSym k::xs) => sealed_form (sealed_refs n) sc k xs
                          | _ => NONE)))
End
Definition sealed_guard_def:
 sealed_guard fuel e = case sealed_refs fuel [] e of
   SOME deps => EVERY (\s. sealed_member s sealed_primitives) deps | _ => F
End

Definition sealed_L_def:
 sealed_L xs = FOLDR FPair FNil xs
End
Definition sealed_node_eqb_def:
 (sealed_node_eqb FNil FNil = T) /\
 (sealed_node_eqb (FSym s) (FSym t) = (s = t)) /\
 (sealed_node_eqb (FText s) (FText t) = (s = t)) /\
 (sealed_node_eqb (FNum n) (FNum m) = (n = m)) /\
 (sealed_node_eqb (FPair a b) (FPair c d) = (sealed_node_eqb a c /\ sealed_node_eqb b d)) /\
 (sealed_node_eqb _ _ = F)
End
Definition sealed_sym_def:
 sealed_sym s = FSym (buriEncoder$ws s)
End
Definition sealed_binding_def:
 sealed_binding p = case elements p of
   SOME [_;t] => (case elements t of
     SOME [FSym k;FPair (FSym name) args;body] =>
       if k = buriEncoder$ws "define" then
         SOME (sealed_L [FSym name;sealed_L [sealed_sym "lambda";args;body]])
       else NONE
   | _ => NONE)
 | _ => NONE
End
Definition sealed_targets_def:
 sealed_targets root = case elements root of
   SOME [a;b;c] => (case (sealed_binding a,sealed_binding b,sealed_binding c) of
     (SOME x,SOME y,SOME z) => SOME (sealed_L [x;y;z]) | _ => NONE)
 | _ => NONE
End
Definition sealed_app_def:
 sealed_app s xs = sealed_L (FSym s::xs)
End
Definition sealed_lam_def:
 sealed_lam args body = sealed_app (buriEncoder$ws "lambda") [sealed_L (MAP FSym args);body]
End
Definition sealed_helper_template_def:
 sealed_helper_template =
  let app = (\s. sealed_app (buriEncoder$ws s)) ;
      lam = (\args. sealed_lam (MAP buriEncoder$ws args)) in
  sealed_L [
 sealed_L [sealed_sym "non-rational-/";lam ["x";"y"] (app "/" [sealed_sym "x";sealed_sym "y"])];
 sealed_L [sealed_sym "kl:floor";lam ["x"] (app "floor" [sealed_sym "x"])];
 sealed_L [sealed_sym "kl:=";lam ["x";"y"] (app "equal?" [sealed_sym "x";sealed_sym "y"])];
 sealed_L [sealed_sym "kl:_scm.assert-boolean";lam ["x"]
   (app "if" [app "boolean?" [sealed_sym "x"];sealed_sym "x";
     app "error" [app "quote" [sealed_sym "sealed-encoder"];FText (buriEncoder$ws "Expected boolean")]])];
 sealed_L [sealed_sym "kl:buri.exact-integer?";lam ["x"]
   (app "and" [app "number?" [sealed_sym "x"];app "integer?" [sealed_sym "x"];app "exact?" [sealed_sym "x"]])];
 sealed_L [sealed_sym "kl:symbol?";lam ["x"] (app "symbol?" [sealed_sym "x"])];
 sealed_L [sealed_sym "kl:str";lam ["x"] (app "if" [app "symbol?" [sealed_sym "x"];
   app "symbol->string" [sealed_sym "x"];app "number->string" [sealed_sym "x";FNum 10]])]]
End
Definition sealed_linked_def:
 sealed_linked capsule records = case (elements capsule,sealed_targets records) of
   (SOME [hd;bs;entry],SOME ts) => (case elements bs of
      SOME xs => sealed_node_eqb hd (sealed_sym "letrec") /\
        sealed_node_eqb entry (sealed_sym "kl:buri.wire") /\
        sealed_node_eqb (sealed_L (TAKE 7 xs)) sealed_helper_template /\
        sealed_node_eqb (sealed_L (DROP 7 xs)) ts
    | _ => F)
 | _ => F
End
Definition sealed_syntax_def:
 sealed_syntax = MAP buriEncoder$ws ["lambda";"let";"let*";"letrec";"if";"and";"or";"quote"]
End
Definition sealed_imports_def:
 sealed_imports = sealed_L (MAP FSym (sealed_syntax ++ sealed_primitives))
End
Definition sealed_unpack_def:
 sealed_unpack bits = case decode_text bits of
   SOME (Cons (Atom F k) (Cons tagged DNil)) =>
    if k = buriEncoder$ws "buri-sealed-1" then untag 300 tagged else NONE
 | _ => NONE
End
Definition sealed_check_def:
 sealed_check bits = case sealed_unpack bits of
   SOME root => (case elements root of
     SOME [capsule;records;imps] => (case observed_check_program 300 records of
       SOME _ => sealed_guard 300 capsule /\ sealed_linked capsule records /\
                 sealed_node_eqb imps sealed_imports
     | _ => F)
   | _ => F)
 | _ => F
End

val goals = [
 ("Sealed.member_exact", “!s xs. sealed_member s xs <=> MEM s xs”),
 ("Sealed.guard_sound", “!fuel e. sealed_guard fuel e ==>
   ?deps. sealed_refs fuel [] e = SOME deps /\ EVERY (\s. MEM s sealed_primitives) deps”),
 ("Sealed.guard_complete", “!fuel e deps. sealed_refs fuel [] e = SOME deps ==>
   EVERY (\s. MEM s sealed_primitives) deps ==> sealed_guard fuel e”),
 (* The arbitrary codomain V is a HOL type parameter. *)
 ("Sealed.resolution_noninterference", “!fuel e deps (prior:wstr -> 'a) later.
   sealed_guard fuel e ==> sealed_refs fuel [] e = SOME deps ==>
   (!s. MEM s sealed_primitives ==> prior s = later s) ==>
   MAP prior deps = MAP later deps”),
 ("Sealed.no_dynamic_authority", “!fuel e deps.
   sealed_guard fuel e ==> sealed_refs fuel [] e = SOME deps ==>
   ~MEM (buriEncoder$ws "eval") deps /\ ~MEM (buriEncoder$ws "set!") deps /\
   ~MEM (buriEncoder$ws "interaction-environment") deps /\
   ~MEM (buriEncoder$ws "shen-global-get") deps /\ ~MEM (buriEncoder$ws "fork-thread") deps”),
 ("SealedCapture.node_eqb_sound", “!a b. sealed_node_eqb a b ==> a = b”),
 ("SealedCapture.linked_exact", “!capsule records. sealed_linked capsule records ==>
   ?bs xs ts. elements capsule = SOME [sealed_sym "letrec";bs;sealed_sym "kl:buri.wire"] /\
    elements bs = SOME xs /\ sealed_targets records = SOME ts /\
    sealed_L (TAKE 7 xs) = sealed_helper_template /\ sealed_L (DROP 7 xs) = ts”),
 ("SealedCapture.check_sound", “!bits. sealed_check bits ==>
   ?root capsule records sp tp deps.
    sealed_unpack bits = SOME root /\ elements root = SOME [capsule;records;sealed_imports] /\
    observed_check_program 300 records = SOME (sp,tp) /\
    sealed_linked capsule records /\ sealed_refs 300 [] capsule = SOME deps /\
    EVERY (\s. MEM s sealed_primitives) deps /\ nprogram_resolves sp /\ target_resolves tp”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    type_vars_in_term tm = (if id = "Sealed.resolution_noninterference" then [alpha] else [])
 then print ("BURI_GOAL Sealed." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "Sealed." goals;
val _ = export_theory();
