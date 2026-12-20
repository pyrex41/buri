open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriChezLayoutTheory buriChezWordTheory buriChezNpReaderTheory buriChezNpCoreTheory buriChezPrimRawTheory;
val _ = new_theory "buriChezPrimExpand";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["env", "body", "run", "op", "x", "label", "info", "prim", "world", "var"];
Datatype:
 triv = TVar string | TImm int
End
Datatype:
 wexpr = WTriv triv
       | WLogor triv triv
       | WAddOvfl triv triv
       | WIf wpred wexpr wexpr
       | WLet string wexpr wexpr
       | WLabel string wexpr
       | WGoto string
       | WPariah wexpr
       | WCallPrim string (triv list)
       | WCallLib string (triv list) ;
 wpred = PLogNotTest wexpr triv | POverflow
End
Definition z_of_atom_def:
 z_of_atom x =
   case x of
     buriChezNpReader$Atom (c::r) =>
       (if buriChezNpReader$is c 45 then
          OPTION_MAP (λn. -(&n):int) (buriChezNpCore$nat_of_atom (buriChezNpReader$Atom r))
        else OPTION_MAP (λn. &n:int) (buriChezNpCore$nat_of_atom x))
   | _ => NONE
End
Definition read_triv_def:
 read_triv x =
   case x of
     buriChezNpReader$Atom _ => OPTION_MAP TVar (buriChezNpCore$is_uvar_atom x)
   | buriChezNpReader$Lst [buriChezNpReader$Atom kw;n] =>
       (if kw = "immediate" then OPTION_MAP TImm (z_of_atom n) else NONE)
   | _ => NONE
End
Definition read_trivs_def:
 (read_trivs [] = SOME []) /\
 (read_trivs (x::r) =
   case (read_triv x,read_trivs r) of
     (SOME t,SOME ts) => SOME (t::ts)
   | _ => NONE)
End
Definition is_null_info_def:
 is_null_info x =
   case x of
     buriChezNpReader$Rec [buriChezNpReader$Atom a] => a = "info:info"
   | _ => F
End
Definition is_overflow_cc_info_def:
 is_overflow_cc_info x =
   case x of
     buriChezNpReader$Rec [buriChezNpReader$Atom a;
       buriChezNpReader$Atom k1;buriChezNpReader$Atom v1;
       buriChezNpReader$Atom k2;buriChezNpReader$Atom v2;
       buriChezNpReader$Atom k3;buriChezNpReader$Atom v3] =>
       a = "info:info-condition-code" /\
       k1 = "type=" /\ v1 = "overflow" /\
       k2 = "reversed?=" /\ v2 = "#f" /\
       k3 = "invertible?=" /\ v3 = "#t"
   | _ => F
End
Definition wcall_info_ok_def:
 wcall_info_ok info = buriChezPrimRaw$call_info_ok info T
End
Definition library_literal_def:
 library_literal x =
   case x of
     buriChezNpReader$Lst [buriChezNpReader$Atom kw;
       buriChezNpReader$Rec [buriChezNpReader$Atom a;
         buriChezNpReader$Atom k1;buriChezNpReader$Atom v1;
         buriChezNpReader$Atom k2;buriChezNpReader$Atom v2;
         buriChezNpReader$Atom k3;
         buriChezNpReader$Vec [buriChezNpReader$Atom ls;buriChezNpReader$Atom nm;_];
         buriChezNpReader$Atom k4;buriChezNpReader$Atom v4]] =>
       (if kw = "literal" /\ a = "info:info-literal" /\
           k1 = "indirect?=" /\ v1 = "#f" /\
           k2 = "type=" /\ v2 = "library" /\
           k3 = "addr=" /\ ls = "libspec" /\
           k4 = "offset=" /\ v4 = "0"
        then SOME nm else NONE)
   | _ => NONE
End
Definition primref_name_def:
 primref_name x =
   case x of
     buriChezNpReader$Rec (buriChezNpReader$Atom a::buriChezNpReader$Atom nm::_) =>
       (if TAKE 8 a = "primref." then SOME nm else NONE)
   | _ => NONE
End

Definition wden_pred_def:
 wden_pred recur p =
   case p of
     buriChezNpReader$Lst [buriChezNpReader$Atom kw;info;buriChezNpReader$Atom opr;e;t] =>
       (if kw = "inline" /\ is_null_info info /\ opr = "%log!test" then
          (case (recur e,read_triv t) of
             (SOME e',SOME t') => SOME (PLogNotTest e' t')
           | _ => NONE)
        else NONE)
   | buriChezNpReader$Lst [buriChezNpReader$Atom kw;info;buriChezNpReader$Atom opr] =>
       (if kw = "inline" /\ is_overflow_cc_info info /\ opr = "%condition-code"
        then SOME POverflow else NONE)
   | _ => NONE
End

Definition wden_step_def:
 wden_step recur x =
   case x of
     buriChezNpReader$Atom _ => OPTION_MAP WTriv (read_triv x)
   | buriChezNpReader$Lst (buriChezNpReader$Atom kw::rest) =>
     (if kw = "immediate" then OPTION_MAP WTriv (read_triv x)
      else if kw = "inline" then
        (case rest of
           [info;buriChezNpReader$Atom opr;a;b] =>
             (if is_null_info info then
                (case (read_triv a,read_triv b) of
                   (SOME a',SOME b') =>
                     (if opr = "%logor" then SOME (WLogor a' b')
                      else if opr = "%+/ovfl" then SOME (WAddOvfl a' b')
                      else NONE)
                 | _ => NONE)
              else NONE)
         | _ => NONE)
      else if kw = "goto" then
        (case rest of [buriChezNpReader$Atom l] => SOME (WGoto l) | _ => NONE)
      else if kw = "if" then
        (case rest of
           [p;a;b] =>
             (case (wden_pred recur p,recur a,recur b) of
                (SOME p',SOME a',SOME b') => SOME (WIf p' a' b')
              | _ => NONE)
         | _ => NONE)
      else if kw = "let" then
        (case rest of
           [buriChezNpReader$Lst [buriChezNpReader$Lst [v;e]];bod] =>
             (case (buriChezNpCore$is_uvar_atom v,recur e,recur bod) of
                (SOME v',SOME e',SOME b') => SOME (WLet v' e' b')
              | _ => NONE)
         | _ => NONE)
      else if kw = "label" then
        (case rest of [buriChezNpReader$Atom l;bod] => OPTION_MAP (WLabel l) (recur bod)
                    | _ => NONE)
      else if kw = "seq" then
        (case rest of [buriChezNpReader$Lst [buriChezNpReader$Atom p];e] =>
           (if p = "pariah" then OPTION_MAP WPariah (recur e) else NONE)
         | _ => NONE)
      else if kw = "call" then
        (case rest of
           info::buriChezNpReader$Atom mdcl::opr::args =>
             (if mdcl = "#f" /\ wcall_info_ok info then
                (case read_trivs args of
                   SOME ts =>
                     (case (primref_name opr,library_literal opr) of
                        (SOME nm,_) => SOME (WCallPrim nm ts)
                      | (NONE,SOME nm) => SOME (WCallLib nm ts)
                      | (NONE,NONE) => NONE)
                 | NONE => NONE)
              else NONE)
         | _ => NONE)
      else NONE)
   | _ => NONE
End

Definition wden_def:
 (wden 0 = (\x. NONE)) /\
 (wden (SUC f) = wden_step (wden f))
End

Definition wden_fuel_def:
 wden_fuel = (64:num)
End

Definition wlabels_def:
 (wlabels (WIf p a b) = plabels p ++ (wlabels a ++ wlabels b)) /\
 (wlabels (WLet x a b) = wlabels a ++ wlabels b) /\
 (wlabels (WLabel l b) = (l,b)::wlabels b) /\
 (wlabels (WPariah b) = wlabels b) /\
 (wlabels _ = []) /\
 (plabels (PLogNotTest e t) = wlabels e) /\
 (plabels POverflow = [])
End

Definition signed_overflow_def:
 signed_overflow (a:int) (b:int) =
   ~(-buriChezWord$half <= buriChezWord$swrap a + buriChezWord$swrap b /\
     buriChezWord$swrap a + buriChezWord$swrap b < buriChezWord$half)
End

Definition wlookup_def:
 (wlookup (x:string) ([]:(string # int) list) = NONE) /\
 (wlookup x ((y,v)::r) = if x = y then SOME v else wlookup x r)
End

Definition tval_def:
 tval env t = (case t of TVar x => wlookup x env | TImm z => SOME z)
End

Definition tvals_def:
 (tvals env [] = SOME []) /\
 (tvals env (t::r) =
    case (tval env t,tvals env r) of
      (SOME v,SOME vs) => SOME (v::vs)
    | _ => NONE)
End

Definition label_body_def:
 (label_body (l:string) ([]:(string # wexpr) list) = NONE) /\
 (label_body l ((l',b)::r) = if l = l' then SOME b else label_body l r)
End

Definition weval_def:
 (weval (prim:string -> int list -> 'a -> (int # 'a) option)
        (lib:string -> int list -> 'a -> (int # 'a) option)
        0 lt env fl e (w:'a) = (NONE:((int # bool option) # 'a) option)) /\
 (weval prim lib (SUC f) lt env fl e w =
    case e of
      WTriv t => OPTION_MAP (\v. ((v,fl),w)) (tval env t)
    | WLogor a b =>
        (case (tval env a,tval env b) of
           (SOME x,SOME y) => SOME ((int_bitwise$int_or x y,NONE),w)
         | _ => NONE)
    | WAddOvfl a b =>
        (case (tval env a,tval env b) of
           (SOME x,SOME y) => SOME ((buriChezWord$wrap (x+y),SOME (signed_overflow x y)),w)
         | _ => NONE)
    | WIf p a b =>
        (case wpeval prim lib f lt env fl p w of
           SOME ((T,fl'),w') => weval prim lib f lt env fl' a w'
         | SOME ((F,fl'),w') => weval prim lib f lt env fl' b w'
         | NONE => NONE)
    | WLet x a b =>
        (case weval prim lib f lt env fl a w of
           SOME ((v,fl'),w') => weval prim lib f lt ((x,v)::env) fl' b w'
         | NONE => NONE)
    | WLabel _ b => weval prim lib f lt env fl b w
    | WGoto l =>
        (case label_body l lt of
           SOME b => weval prim lib f lt env fl b w
         | NONE => NONE)
    | WPariah b => weval prim lib f lt env fl b w
    | WCallPrim nm ts =>
        (case tvals env ts of
           SOME vs => OPTION_MAP (\r. ((FST r,NONE),SND r)) (prim nm vs w)
         | NONE => NONE)
    | WCallLib nm ts =>
        (case tvals env ts of
           SOME vs => OPTION_MAP (\r. ((FST r,NONE),SND r)) (lib nm vs w)
         | NONE => NONE)) /\
 (wpeval prim lib 0 lt env fl p w = NONE) /\
 (wpeval prim lib (SUC f) lt env fl p w =
    case p of
      PLogNotTest e t =>
        (case (weval prim lib f lt env fl e w,tval env t) of
           (SOME ((v,_),w'),SOME m) => SOME ((int_bitwise$int_and v m = 0,NONE),w')
         | _ => NONE)
    | POverflow => (case fl of SOME b => SOME ((b,fl),w) | NONE => NONE))
Termination
 WF_REL_TAC `measure (\z. case z of INL (prim,lib,n,lt,env,fl,e,w) => n
                                  | INR (prim,lib,n,lt,env,fl,p,w) => n)` >>
 simp []
End

Definition run_def:
 run prim lib fuel env e w =
    OPTION_MAP (\((v,flag),w'). (v,w'))
      (weval prim lib fuel (wlabels e) env NONE e w)
End

Definition triv_var_def:
 triv_var t = (case t of TVar x => SOME x | TImm _ => NONE)
End

Definition is_var_def:
 is_var x t = (case t of TVar y => x = y | TImm _ => F)
End

Definition plus_expansion_def:
 plus_expansion a b output =
   case output of
     WIf (PLogNotTest (WLogor a1 b1) (TImm m))
         (WLet t (WAddOvfl a2 b2)
            (WIf POverflow (WLabel l (WPariah (WCallLib nm [a3;b3]))) (WTriv t1)))
         (WGoto l1) =>
        is_var a a1 /\ is_var b b1 /\ m = 7 /\
        is_var a a2 /\ is_var b b2 /\ is_var a a3 /\ is_var b b3 /\
        nm = "+" /\ is_var t t1 /\ l = l1 /\ t <> a /\ t <> b
   | _ => F
End

Definition check_expand_plus_def:
 check_expand_plus input output =
   case input of
     WCallPrim nm [TVar a;TVar b] => nm = "+" /\ plus_expansion a b output
   | _ => F
End

Definition fix_plus_contract_def:
 fix_plus_contract (prim:string -> int list -> 'a -> (int # 'a) option) <=>
   !x y w. buriChezWord$fx_range x ==> buriChezWord$fx_range y ==>
     buriChezWord$fx_range (x + y) ==>
     prim "+" [buriChezWord$fx_enc x;buriChezWord$fx_enc y] w =
       SOME (buriChezWord$fx_enc (x + y),w)
End

Definition lib_plus_is_prim_def:
 lib_plus_is_prim (prim:string -> int list -> 'a -> (int # 'a) option) lib <=>
   !vs w. lib "+" vs w = prim "+" vs w
End

val goals = [
("mask7", ``buriChezLayout$mask_fixnum = (7:int)``),
 ("is_var_eq", ``!x t. is_var x t = T ==> t = TVar x``),
 ("plus_expansion_shape", ``!a b expr. plus_expansion a b expr = T ==>
    ?t l. expr = WIf (PLogNotTest (WLogor (TVar a) (TVar b)) (TImm 7))
      (WLet t (WAddOvfl (TVar a) (TVar b))
         (WIf POverflow (WLabel l (WPariah (WCallLib "+" [TVar a; TVar b]))) (WTriv (TVar t))))
      (WGoto l) /\ t <> a /\ t <> b``),
 ("lookup_shadow", ``!t a (v:int) env. t <> a ==> wlookup a ((t,v)::env) = wlookup a env``),
 ("plus_expansion_fast", ``!a b expr. plus_expansion a b expr = T ==>
    !prim lib env x y (w:'a) (fuel:num).
      wlookup a env = SOME (buriChezWord$fx_enc x) ==>
      wlookup b env = SOME (buriChezWord$fx_enc y) ==>
      buriChezWord$fx_range x ==> buriChezWord$fx_range y ==>
      buriChezWord$fx_range (x+y) ==> 6 <= fuel ==>
      buriChezPrimExpand$run prim lib fuel env expr w = SOME (buriChezWord$fx_enc (x+y),w)``),
 ("plus_expansion_slow", ``!a b expr. plus_expansion a b expr = T ==>
    !prim lib env va vb (w:'a) (fuel:num).
      wlookup a env = SOME va ==> wlookup b env = SOME vb ==> 6 <= fuel ==>
      (buriChezWord$chez_mask_or va vb <> 0 \/ signed_overflow va vb = T) ==>
      buriChezPrimExpand$run prim lib fuel env expr w = lib "+" [va;vb] w``),
 ("check_expand_plus_sound", ``!input output. check_expand_plus input output = T ==>
    !prim lib. fix_plus_contract prim ==> lib_plus_is_prim prim lib ==>
    !env (w:'a) (fuel:num).
      (!v z. wlookup v env = SOME z ==> buriChezWord$word_ok z) ==> 6 <= fuel ==>
      buriChezPrimExpand$run prim lib fuel env output w =
      buriChezPrimExpand$run prim lib fuel env input w``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL ChezPrimExpand." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezPrimExpand." goals;
val _ = export_theory();
