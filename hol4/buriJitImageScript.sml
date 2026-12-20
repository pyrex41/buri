open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory intLib bitTheory logrootTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLControlTheory
     buriJitLowerStepTheory buriJitLowerStage0Theory
     buriJitBytecodeTheory buriJitLoaderTheory buriJitMachineTheory;
val _ = numLib.prefer_num();
val _ = new_theory "buriJitImage";

Type mem = “:num trie”
Definition key_def:
 key i = succ_pos (binary_of_num i)
End
Definition rd_def:
 rd (m:mem) i = tget (key i) m
End
Definition mem_go_def:
 (mem_go i [] (m:mem) = m) /\
 (mem_go i (w::r) m = mem_go (SUC i) r (tset (key i) w m))
End
Definition mem_of_def:
 mem_of base ws m = mem_go base ws m
End

(* Low-bit masks and right shifts on unsigned naturals. *)
Definition mask32_def:
 mask32 = (4294967295:num)
End
Definition is_hdr_def:
 is_hdr w = (w MOD 8 = 7)
End
Definition htype_def:
 htype w = (w DIV 8) MOD 32
End
Definition hsize_def:
 hsize w = w DIV 256
End
Definition tag_def:
 tag v = v MOD 8
End
Definition woff_def:
 woff v = v DIV 8
End
Definition obj_words_def:
 obj_words (ty:num) n =
   if ty = 1 \/ ty = 2 then MAX 2 (1 + (n + 7) DIV 8)
   else if ty = 3 then 4 else if ty = 4 then 2
   else if ty = 5 then MAX 2 (1 + n) else if ty = 6 then 3 + n
   else if ty = 7 then 5 else if ty = 8 then 10
   else if ty = 9 \/ ty = 10 then 3 else if ty = 11 then 5 else 0
End

Datatype:
 header = <| h_build : num list; h_heap : num; h_cells : num; h_consts : num;
             h_nsym : num; h_intern : num; h_pcount : num; h_pcheck : num |>
End
Definition magic_word_def:
 magic_word = (83 + 74 * 256 + 72 * 65536 + 73 * 16777216 + 2 * 4294967296:num)
End
Definition end_word_def:
 end_word = FOLDR (λb acc. b + 256 * acc) 0 (MAP ORD "SJHI-END")
End
Definition bytes8_def:
 (bytes8 w 0 = []) /\
 (bytes8 w (SUC k) = w MOD 256 :: bytes8 (w DIV 256) k)
End
Definition get_def:
 get m i = case rd m i of SOME w => w | NONE => 0
End
Definition parse_header_def:
 parse_header m n =
   case (rd m 0,rd m 5,rd m 6,rd m 7,rd m 8,rd m (n-2),rd m (n-1)) of
     (SOME w0,SOME ws,SOME hw,SOME ce,SOME cc,SOME len,SOME em) =>
       if w0 = magic_word /\ ws = 8 /\ em = end_word /\ len = 8*n /\
          n = 13 + hw + ce + cc + 2 then
         SOME <| h_build := FLAT (MAP (λi. bytes8 (get m i) 8) [1;2;3;4]);
                 h_heap := hw; h_cells := ce; h_consts := cc;
                 h_nsym := get m 9; h_intern := get m 10;
                 h_pcount := get m 11; h_pcheck := get m 12 |>
       else NONE
   | _ => NONE
End

Definition walk_def:
 (walk 0 m hb s e acc = if s = e then SOME (REVERSE acc) else NONE) /\
 (walk (SUC f) m hb s e acc =
    if s = e then SOME (REVERSE acc) else if e < s then NONE else
    case rd m (hb+s) of
      NONE => NONE
    | SOME w =>
        if is_hdr w then
          let k = obj_words (htype w) (hsize w) in
          if k = 0 then NONE else walk f m hb (s+k) e ((s,htype w)::acc)
        else walk f m hb (s+2) e ((s,0)::acc))
End
Definition starts_of_def:
 (starts_of [] (tr:mem) = tr) /\
 (starts_of ((off,ty)::r) tr = starts_of r (tset (key off) ty tr))
End
Definition walk_ranges_def:
 (walk_ranges fuel m hb [] = SOME []) /\
 (walk_ranges fuel m hb ((s,e)::r) =
    case (walk fuel m hb s e [],walk_ranges fuel m hb r) of
      (SOME a,SOME b) => SOME (a ++ b)
    | _ => NONE)
End


Datatype:
 ctx = <| c_mem : mem; c_hb : num; c_cb : num; c_kb : num; c_fuel : num;
          c_objs : (num # num) list; c_starts : num trie;
          c_cellsym : positive option trie; c_symcell : num trie;
          c_closym : positive option trie |>
End

Definition at_type_def:
 at_type (st:num trie) v = tget (key (woff v)) st
End

Definition byte_at_def:
 byte_at m a i =
   OPTION_MAP (\w. (w DIV (2 ** (8 * (i MOD 8)))) MOD 256)
              (rd m (a + 1 + i DIV 8))
End

Definition bytes_go_def:
 (bytes_go m a i 0 = SOME []) /\
 (bytes_go m a i (SUC k) =
   case (byte_at m a i, bytes_go m a (SUC i) k) of
     (SOME b,SOME r) => SOME (b::r)
   | _ => NONE)
End

Definition obj_bytes_def:
 obj_bytes m a =
   case rd m a of SOME h => bytes_go m a 0 (hsize h) | NONE => NONE
End

Definition deref_def:
 deref (m:mem) (hb:num) st v tg ty =
   if tag v = tg then
     (case at_type st v of
        SOME tagid => if tagid = ty then SOME (hb + woff v) else NONE
      | NONE => NONE)
   else NONE
End

Definition str_bytes_def:
 str_bytes m hb st v ty =
   case deref m hb st v 1 ty of SOME a => obj_bytes m a | NONE => NONE
End

Definition sym_text_def:
 sym_text m hb st v =
   case deref m hb st v 6 3 of
     SOME a => (case rd m (a + 1) of
                  SOME nm => OPTION_MAP (MAP binary_of_num) (str_bytes m hb st nm 1)
                | NONE => NONE)
   | NONE => NONE
End

Definition cell_mask_def:
 cell_mask = (72057594037927935:num)
End

Definition claim_def:
 claim k (s:positive) t =
   case tget k t of NONE => tset k (SOME s) t | SOME _ => tset k NONE t
End

Definition symbols_def:
 (symbols m hb st [] = []) /\
 (symbols m hb st ((off,(ty:num))::r) =
   if ty = 3 then
     let w = get m (hb + off + 3) in
     case sym_text m hb st (off * 8 + 6) of
       SOME s => (sym_of_text s, w MOD (cell_mask + 1), w)::symbols m hb st r
     | NONE => symbols m hb st r
   else symbols m hb st r)
End

Definition ctx_of_def:
 ctx_of m hb cb kb fuel rs =
   case walk_ranges fuel m hb rs of
     NONE => NONE
   | SOME objs =>
     let st = starts_of objs Leaf in
     let syms = symbols m hb st objs in
     let cs = FOLDL (\t (s,c,raw). claim (key c) s t) Leaf syms in
     let sc = FOLDL (\t (s,c,raw). tset s c t) Leaf syms in
     let cl = FOLDL (\t (s,c,raw).
       case rd m (cb + 2 * c + 1) of
         SOME f => if tag f = 5 then claim (key (woff f)) s t else t
       | NONE => t) Leaf syms in
     SOME <| c_mem := m; c_hb := hb; c_cb := cb; c_kb := kb; c_fuel := fuel;
             c_objs := objs; c_starts := st; c_cellsym := cs; c_symcell := sc;
             c_closym := cl |>
End

Type image = “:header # ctx”
Definition parse_image_def:
 parse_image m n =
   case parse_header m n of
     NONE => NONE
   | SOME h =>
     (case ctx_of m 13 (13 + h.h_heap) (13 + h.h_heap + h.h_cells)
                  h.h_heap [(0,h.h_heap)] of
        SOME c => SOME (h,c)
      | NONE => NONE)
End

Definition fixz_def:
 fixz (v:num) = if v < 9223372036854775808 then &(v DIV 4) : int
                else &(v DIV 4) - 4611686018427387904
End

Definition dval_def:
 (dval c 0 v = NONE) /\
 (dval c (SUC f) v =
   let m = c.c_mem; hb = c.c_hb; st = c.c_starts in
   if v MOD 4 = 0 then SOME (VFix (fixz v)) else
   case tag v of
     2 => if v = 2 then SOME VNil else if v = 10 then SOME (VBool F)
          else if v = 18 then SOME (VBool T) else NONE
   | 3 => (case deref m hb st v 3 0 of
             NONE => NONE
           | SOME a =>
             (case (rd m a, rd m (a + 1)) of
                (SOME x,SOME y) =>
                  (case (dval c f x,dval c f y) of
                     (SOME p,SOME q) => SOME (VPair p q)
                   | _ => NONE)
              | _ => NONE))
   | 6 => OPTION_MAP (\s. VSym (sym_of_text s)) (sym_text m hb st v)
   | 1 => (case at_type st v of
             SOME 1 => OPTION_MAP (\s. VStr (MAP binary_of_num s)) (str_bytes m hb st v 1)
           | SOME 4 => OPTION_MAP VReal (rd m (hb + woff v + 1))
           | _ => NONE)
   | _ => NONE)
End

Definition image_or_def:
 image_or x y = bit$BITWISE (SUC (MAX (LOG2 (SUC x)) (LOG2 (SUC y)))) (\a b. a \/ b) x y
End

Definition rotr1_def:
 rotr1 x = image_or (x DIV 2) ((x MOD 2) * 2 ** 31)
End

Definition unpack_def:
 (unpack [] x sh = if sh = 0 then [] else [rotr1 (x MOD 4294967296)]) /\
 (unpack (b::r) x sh =
    let x' = image_or x ((b MOD 128) * 2 ** sh) in
    if (b DIV 128) MOD 2 = 0 then rotr1 (x' MOD 4294967296) :: unpack r 0 0
    else unpack r x' (sh + 7))
End

Definition operand_of_word_def:
 operand_of_word x =
   if (x DIV 2147483648) MOD 2 = 1 then OConst (x - 2147483648) else OSlot x
End

Definition prim_at_def:
 prim_at i =
   if i < LENGTH buriJitMachine$prim_table then
     SOME (FST (SND (EL i buriJitMachine$prim_table)))
   else NONE
End

Definition take_def:
 (take 0 (l:num list) = SOME ([],l)) /\
 (take (SUC n) [] = NONE) /\
 (take (SUC n) (x::r) =
   case take n r of SOME (a,b) => SOME (x::a,b) | NONE => NONE)
End

Definition cell_sym_def:
 cell_sym c k =
   case tget (key k) (c.c_cellsym) of SOME (SOME s) => SOME s | _ => NONE
End

Definition slot_sym_def:
 slot_sym c k =
   case rd (c.c_mem) (c.c_kb + k) of
     NONE => NONE
   | SOME v =>
     if tag v = 5 then
       (case tget (key (woff v)) (c.c_closym) of SOME (SOME s) => SOME s | _ => NONE)
     else if tag v = 6 then
       OPTION_MAP (\s. sym_of_text s)
                  (sym_text (c.c_mem) (c.c_hb) (c.c_starts) v)
     else NONE
End

Definition dins1_def:
 dins1 (c:ctx) (opc:num) (ws:num list) =
 case (opc,ws) of
   (0,d::s::r) => SOME (IMove d s,r)
 | (1,d::k::r) => SOME (IConst d k,r)
 | (2,d::i::r) => SOME (ICapture d i,r)
 | (3,d::k::n::r) =>
     (case take n r of
        SOME (ss,rest) => SOME (IClosure d k ss,rest)
      | NONE => NONE)
 | (4,d::p::n::r) =>
     (case (prim_at p,take n r) of
        (SOME pr,SOME (os,rest)) => SOME (IPrim d pr (MAP operand_of_word os),rest)
      | _ => NONE)
 | (5,l::r) => SOME (ILabel l,r)
 | (6,l::r) => SOME (IJump l,r)
 | (7,w::l::r) => SOME (IJumpIfFalse (operand_of_word w) l,r)
 | (8,d::a::f::n::r) => OPTION_MAP (\s. (ICall d a s n,r)) (cell_sym c f)
 | (9,d::a::f::n::r) => OPTION_MAP (\s. (ICallSealed d a s n,r)) (slot_sym c f)
 | (10,d::a::n::r) => SOME (ICallValue d a n,r)
 | (11,a::f::n::r) => OPTION_MAP (\s. (ITail a s n,r)) (cell_sym c f)
 | (12,a::f::n::r) => OPTION_MAP (\s. (ITailSealed a s n,r)) (slot_sym c f)
 | (13,a::n::r) => SOME (ITailValue a n,r)
 | (14,w::r) => SOME (IReturn (operand_of_word w),r)
 | (15,l::r) => SOME (IPushHandler l,r)
 | (16,r) => SOME (IPopHandler,r)
 | (17,d::r) => SOME (IException d,r)
 | (18,n::l::r) => SOME (IEntry n l,r)
 | (19,s::n::l::r) => SOME (IJumpUnlessEntry s n l,r)
 | (20,f::n::r) => OPTION_MAP (\s. (IInline s n,r)) (cell_sym c f)
 | _ => NONE
End

Definition dins_def:
 (dins c fuel [] = SOME []) /\
 (dins c 0 (opc::r) = NONE) /\
 (dins c (SUC f) (opc::r) =
    case dins1 c opc r of
      SOME (i,rest) => OPTION_MAP (CONS i) (dins c f rest)
    | NONE => NONE)
End

Definition seqN_def:
 (seqN b 0 = []) /\
 (seqN b (SUC k) = b::seqN (SUC b) k)
End

Definition dcode_def:
 (dcode (c:ctx) 0 (v:num) = (NONE:code option)) /\
 (dcode c (SUC f) v =
   let m = c.c_mem in
   case deref m (c.c_hb) (c.c_starts) v 1 8 of
     NONE => NONE
   | SOME a =>
     let vf = c.c_fuel ;
         fld = \i. get m (a + i) ;
         ar = fld 2 ;
         fr = fld 3 ;
         cb = fld 4 ;
         nk = fld 5 ;
         nc = fld 6
     in
     case (dval c vf (fld 7), dval c vf (fld 9),
           str_bytes m (c.c_hb) (c.c_starts) (fld 8) 2,
           all_some (MAP (\i. case rd m (c.c_kb + cb + i) of
                                SOME w => dval c vf w | NONE => NONE) (seqN 0 nk)),
           all_some (MAP (\i. case rd m (c.c_kb + cb + nk + i) of
                                SOME w => dcode c f w | NONE => NONE) (seqN 0 nc))) of
       (SOME name,SOME il,SOME bs,SOME ks,SOME ns) =>
         (let ws = unpack bs 0 0 in
          case dins c (LENGTH ws) ws of
            NONE => NONE
          | SOME instructions34 =>
            let e = (case instructions34 of IEntry n l :: _ => SOME (n,l) | _ => NONE) ;
                hi = ar DIV (2 ** 32)
            in if hi = (case e of SOME (n,_) => n | NONE => 0)
               then SOME (Code name (ar MOD (mask32 + 1)) e fr ks instructions34 ns il)
               else NONE)
     | _ => NONE)
End

Definition fn_code_def:
 fn_code (c:ctx) s =
 case tget s (c.c_symcell) of
   NONE => NONE
 | SOME k =>
   case rd (c.c_mem) (c.c_cb + 2 * k + 1) of
     NONE => NONE
   | SOME fv =>
     case deref (c.c_mem) (c.c_hb) (c.c_starts) fv 5 6 of
       SOME a => if hsize (get (c.c_mem) a) = 0
                 then dcode c (c.c_fuel) (get (c.c_mem) (a + 2))
                 else NONE
     | NONE => NONE
End

Definition prim_idx_def:
 prim_idx (p:buriJitMachine$prim) : num = case p of
   buriJitMachine$PAdd => 0
 | buriJitMachine$PSub => 1
 | buriJitMachine$PMul => 2
 | buriJitMachine$PDiv => 3
 | buriJitMachine$PLt => 4
 | buriJitMachine$PGt => 5
 | buriJitMachine$PLe => 6
 | buriJitMachine$PGe => 7
 | buriJitMachine$PEq => 8
 | buriJitMachine$PNumberp => 9
 | buriJitMachine$PCons => 10
 | buriJitMachine$PHd => 11
 | buriJitMachine$PTl => 12
 | buriJitMachine$PConsp => 13
 | buriJitMachine$PCn => 14
 | buriJitMachine$PPos => 15
 | buriJitMachine$PTlstr => 16
 | buriJitMachine$PStr => 17
 | buriJitMachine$PStringp => 18
 | buriJitMachine$PNString => 19
 | buriJitMachine$PStringN => 20
 | buriJitMachine$PIntern => 21
 | buriJitMachine$PAbsvector => 22
 | buriJitMachine$PAbsvectorp => 23
 | buriJitMachine$PGetAddress => 24
 | buriJitMachine$PSetAddress => 25
 | buriJitMachine$PSet => 26
 | buriJitMachine$PValue => 27
 | buriJitMachine$PSimpleError => 28
 | buriJitMachine$PErrorToString => 29
 | buriJitMachine$PEvalKl => 30
 | buriJitMachine$PGetTime => 31
 | buriJitMachine$POpen => 32
 | buriJitMachine$PClose => 33
 | buriJitMachine$PReadByte => 34
 | buriJitMachine$PWriteByte => 35
 | buriJitMachine$PCharStreamp => 36
 | buriJitMachine$PReadUnitString => 37
 | buriJitMachine$PWriteString => 38
 | buriJitMachine$PInstall => 39
 | buriJitMachine$PSymbolp => 40
 | buriJitMachine$PHash => 41
 | buriJitMachine$PExit => 42
 | buriJitMachine$PSymbolKind => 43
 | buriJitMachine$PFilledVector => 44
 | buriJitMachine$PDictFind => 45
 | buriJitMachine$PDictPut => 46
 | buriJitMachine$PDictRemove => 47
 | buriJitMachine$PDictEntries => 48
 | buriJitMachine$PTaggedp => 49
 | buriJitMachine$PSealedp => 50
 | buriJitMachine$PSealing => 51
 | buriJitMachine$PInlineBody => 52
 | buriJitMachine$PVectorp => 53
 | buriJitMachine$PAbsvector3 => 54
 | buriJitMachine$PQuietp => 55
 | buriJitMachine$PMarkToplevel => 56
 | buriJitMachine$PTraceText => 57
 | buriJitMachine$PBacktrace => 58
 | buriJitMachine$PReadFile => 59
 | buriJitMachine$PIntegerp => 60
 | buriJitMachine$PAppend => 61
 | buriJitMachine$PArityp => 62
 | buriJitMachine$PInlinedp => 63
 | buriJitMachine$PSaveExecutable => 64
 | buriJitMachine$PBytesNew => 65
 | buriJitMachine$PBytesp => 66
 | buriJitMachine$PBytesLength => 67
 | buriJitMachine$PU8 => 68
 | buriJitMachine$PU16 => 69
 | buriJitMachine$PU32 => 70
 | buriJitMachine$PSetU8 => 71
 | buriJitMachine$PSetU16 => 72
 | buriJitMachine$PSetU32 => 73
 | buriJitMachine$PS32 => 74
 | buriJitMachine$PS64 => 75
 | buriJitMachine$PF32 => 76
 | buriJitMachine$PF64 => 77
 | buriJitMachine$PSetS32 => 78
 | buriJitMachine$PSetS64 => 79
 | buriJitMachine$PSetF32 => 80
 | buriJitMachine$PSetF64 => 81
 | buriJitMachine$PStringBytes => 82
 | buriJitMachine$PBytesString => 83
 | buriJitMachine$PCopyBytes => 84
 | buriJitMachine$PBitAnd => 85
 | buriJitMachine$PBitOr => 86
 | buriJitMachine$PBitXor => 87
 | buriJitMachine$PBitNot => 88
 | buriJitMachine$PShiftLeft => 89
 | buriJitMachine$PShiftRight => 90
 | buriJitMachine$PRotate32 => 91
 | buriJitMachine$PBswap32 => 92
 | buriJitMachine$PPopcount => 93
 | buriJitMachine$PClz => 94
 | buriJitMachine$PCtz => 95
 | buriJitMachine$PDecimal => 96
 | buriJitMachine$PPvar => 97
 | buriJitMachine$PPvarp => 98
 | buriJitMachine$PPvarOffset => 99
 | buriJitMachine$PDeref => 100
 | buriJitMachine$PSamep => 101
 | buriJitMachine$PThread => 102
 | buriJitMachine$PForeign => 103
 | buriJitMachine$PPointerp => 104
 | buriJitMachine$PPointerKind => 105
 | buriJitMachine$PPointerAddress => 106
 | buriJitMachine$PBytesPointer => 107
 | buriJitMachine$PPointerString => 108
 | buriJitMachine$PPointerBytes => 109
 | buriJitMachine$PErrno => 110
 | buriJitMachine$PCErrno => 111
 | buriJitMachine$PPointerKill => 112
 | buriJitMachine$PPointerSized => 113
 | buriJitMachine$PSetPointer => 114
 | buriJitMachine$PPointerGuard => 115
 | buriJitMachine$PPointerOwner => 116
 | buriJitMachine$PPointersDead => 117
 | buriJitMachine$PPointerReadOnly => 118
 | buriJitMachine$PCollect => 119
 | buriJitMachine$PWriteBytes => 120
 | buriJitMachine$PRaiseCond => 121
End
Definition prim_eqb_def:
 prim_eqb a b = (prim_idx a = prim_idx b)
End
Definition list_eqb_def:
 (list_eqb (cmp:'a -> 'a -> bool) [] [] = T) /\
 (list_eqb cmp [] (y::ys) = F) /\
 (list_eqb cmp (x::xs) [] = F) /\
 (list_eqb cmp (x::xs) (y::ys) = (cmp x y /\ list_eqb cmp xs ys))
End
Definition val_eqb_def:
 (val_eqb (VFix x0) rhs = (case rhs of VFix y0 => ((x0 = y0)) | _ => F)) /\
 (val_eqb (VReal x0) rhs = (case rhs of VReal y0 => ((x0 = y0)) | _ => F)) /\
 (val_eqb (VSym x0) rhs = (case rhs of VSym y0 => ((x0 = y0)) | _ => F)) /\
 (val_eqb (VBool x0) rhs = (case rhs of VBool y0 => ((x0 = y0)) | _ => F)) /\
 (val_eqb (VNil) rhs = (case rhs of VNil => (T) | _ => F)) /\
 (val_eqb (VCleared) rhs = (case rhs of VCleared => (T) | _ => F)) /\
 (val_eqb (VStr x0) rhs = (case rhs of VStr y0 => (list_eqb $= x0 y0) | _ => F)) /\
 (val_eqb (VPair x0 x1) rhs = (case rhs of VPair y0 y1 => (val_eqb x0 y0 /\ val_eqb x1 y1) | _ => F)) /\
 (val_eqb (VVec x0) rhs = (case rhs of VVec y0 => ((x0 = y0)) | _ => F)) /\
 (val_eqb (VBytes x0) rhs = (case rhs of VBytes y0 => ((x0 = y0)) | _ => F)) /\
 (val_eqb (VClo x0) rhs = (case rhs of VClo y0 => ((x0 = y0)) | _ => F)) /\
 (val_eqb (VExn x0) rhs = (case rhs of VExn y0 => ((x0 = y0)) | _ => F)) /\
 (val_eqb (VStream x0) rhs = (case rhs of VStream y0 => ((x0 = y0)) | _ => F)) /\
 (val_eqb (VPvar x0) rhs = (case rhs of VPvar y0 => ((x0 = y0)) | _ => F))
End
Definition operand_eqb_def:
 (operand_eqb (OSlot x0) rhs = (case rhs of OSlot y0 => ((x0 = y0)) | _ => F)) /\
 (operand_eqb (OConst x0) rhs = (case rhs of OConst y0 => ((x0 = y0)) | _ => F))
End
Definition instr_eqb_def:
 (instr_eqb (IMove x0 x1) rhs = (case rhs of IMove y0 y1 => ((x0 = y0) /\ (x1 = y1)) | _ => F)) /\
 (instr_eqb (IConst x0 x1) rhs = (case rhs of IConst y0 y1 => ((x0 = y0) /\ (x1 = y1)) | _ => F)) /\
 (instr_eqb (ICapture x0 x1) rhs = (case rhs of ICapture y0 y1 => ((x0 = y0) /\ (x1 = y1)) | _ => F)) /\
 (instr_eqb (IClosure x0 x1 x2) rhs = (case rhs of IClosure y0 y1 y2 => ((x0 = y0) /\ (x1 = y1) /\ list_eqb $= x2 y2) | _ => F)) /\
 (instr_eqb (IPrim x0 x1 x2) rhs = (case rhs of IPrim y0 y1 y2 => ((x0 = y0) /\ prim_eqb x1 y1 /\ list_eqb operand_eqb x2 y2) | _ => F)) /\
 (instr_eqb (ILabel x0) rhs = (case rhs of ILabel y0 => ((x0 = y0)) | _ => F)) /\
 (instr_eqb (IJump x0) rhs = (case rhs of IJump y0 => ((x0 = y0)) | _ => F)) /\
 (instr_eqb (IPushHandler x0) rhs = (case rhs of IPushHandler y0 => ((x0 = y0)) | _ => F)) /\
 (instr_eqb (IJumpIfFalse x0 x1) rhs = (case rhs of IJumpIfFalse y0 y1 => (operand_eqb x0 y0 /\ (x1 = y1)) | _ => F)) /\
 (instr_eqb (ICall x0 x1 x2 x3) rhs = (case rhs of ICall y0 y1 y2 y3 => ((x0 = y0) /\ (x1 = y1) /\ (x2 = y2) /\ (x3 = y3)) | _ => F)) /\
 (instr_eqb (ICallSealed x0 x1 x2 x3) rhs = (case rhs of ICallSealed y0 y1 y2 y3 => ((x0 = y0) /\ (x1 = y1) /\ (x2 = y2) /\ (x3 = y3)) | _ => F)) /\
 (instr_eqb (ICallValue x0 x1 x2) rhs = (case rhs of ICallValue y0 y1 y2 => ((x0 = y0) /\ (x1 = y1) /\ (x2 = y2)) | _ => F)) /\
 (instr_eqb (ITail x0 x1 x2) rhs = (case rhs of ITail y0 y1 y2 => ((x0 = y0) /\ (x1 = y1) /\ (x2 = y2)) | _ => F)) /\
 (instr_eqb (ITailSealed x0 x1 x2) rhs = (case rhs of ITailSealed y0 y1 y2 => ((x0 = y0) /\ (x1 = y1) /\ (x2 = y2)) | _ => F)) /\
 (instr_eqb (ITailValue x0 x1) rhs = (case rhs of ITailValue y0 y1 => ((x0 = y0) /\ (x1 = y1)) | _ => F)) /\
 (instr_eqb (IReturn x0) rhs = (case rhs of IReturn y0 => (operand_eqb x0 y0) | _ => F)) /\
 (instr_eqb (IPopHandler) rhs = (case rhs of IPopHandler => (T) | _ => F)) /\
 (instr_eqb (IException x0) rhs = (case rhs of IException y0 => ((x0 = y0)) | _ => F)) /\
 (instr_eqb (IEntry x0 x1) rhs = (case rhs of IEntry y0 y1 => ((x0 = y0) /\ (x1 = y1)) | _ => F)) /\
 (instr_eqb (IJumpUnlessEntry x0 x1 x2) rhs = (case rhs of IJumpUnlessEntry y0 y1 y2 => ((x0 = y0) /\ (x1 = y1) /\ (x2 = y2)) | _ => F)) /\
 (instr_eqb (IInline x0 x1) rhs = (case rhs of IInline y0 y1 => ((x0 = y0) /\ (x1 = y1)) | _ => F))
End
Definition entry_eqb_def:
 (entry_eqb (NONE:(num # num) option) NONE = T) /\
 (entry_eqb (SOME (n,l)) (SOME (n',l')) = ((n = n') /\ (l = l'))) /\
 (entry_eqb _ _ = F)
End
Definition code_eqb_def:
 (code_eqb (Code n ar e fr ks xs ns il) (Code n' ar' e' fr' ks' xs' ns' il') =
   (val_eqb n n' /\ (ar = ar') /\ entry_eqb e e' /\ (fr = fr') /\
    list_eqb val_eqb ks ks' /\ list_eqb instr_eqb xs xs' /\
    code_list_eqb ns ns' /\ val_eqb il il')) /\
 (code_list_eqb [] [] = T) /\
 (code_list_eqb [] (y::ys) = F) /\
 (code_list_eqb (x::xs) [] = F) /\
 (code_list_eqb (x::xs) (y::ys) = (code_eqb x y /\ code_list_eqb xs ys))
Termination
 WF_REL_TAC `measure (λz. case z of INL (x,y) => code_size x | INR (xs,ys) => code1_size xs)` >>
 simp [code_size_def]
End

Datatype:
 verdict = Match positive | Differ positive | Unbuilt positive
         | Undecoded positive | Unparsed
End

Definition check_def_def:
 check_def c form =
   case form of
     VPair (buriJitMachine$VSym d) (VPair (buriJitMachine$VSym g) (VPair code buriJitMachine$VNil)) =>
       if d <> S_defun then Unparsed else
       (case build_code prim_tree 64 code of
          LErr _ => Unbuilt g
        | LOk k => (case fn_code c g of
                      NONE => Undecoded g
                    | SOME k' => if code_eqb k k' then Match g else Differ g))
   | _ => Unparsed
End

Definition tally_def:
 (tally c [] = (0, [])) /\
 (tally c (f::r) =
   let (n,bad) = tally c r in
   case check_def c f of Match _ => (SUC n,bad) | v => (n,v::bad))
End

Definition bit_def:
 bit b = if b then (1:num) else 0
End

(* HOL char has exactly 256 values. Extract low bits first. *)
Definition byte_n_def:
 byte_n (x:char) =
   let a = (\i. bit (ODD (ORD x DIV (2 ** i)))) in
   a 0 + 2 * (a 1 + 2 * (a 2 + 2 * (a 3 + 2 * (a 4 + 2 * (a 5 + 2 * (a 6 + 2 * a 7))))))
End

Definition words_of_bytes_def:
 words_of_bytes (bs:char list) =
   case bs of
     octet0::octet1::octet2::octet3::octet4::octet5::octet6::octet7::r =>
       (byte_n octet0 + 256 * (byte_n octet1 + 256 * (byte_n octet2 + 256 * (byte_n octet3 +
        256 * (byte_n octet4 + 256 * (byte_n octet5 + 256 * (byte_n octet6 + 256 * byte_n octet7))))))) ::
       words_of_bytes r
   | _ => []
End

Definition image_mem_def:
 image_mem ws = mem_of 0 ws Leaf
End

Definition image_of_def:
 image_of ws = parse_image (image_mem ws) (LENGTH ws)
End

Definition stage1_files_def:
 stage1_files =
 ["toplevel"; "core"; "sys"; "dict"; "sequent"; "yacc"; "reader"; "prolog"; "track"; "load";
  "writer"; "macros"; "declarations"; "types"; "t-star"; "init"; "shen-jit"; "lower";
  "extension-features"; "extension-launcher"; "extension-programmable-pattern-matching";
  "extension-namespaces"; "extension-expand-dynamic"; "extension-type-annotations"]
End

Definition files_val_def:
 files_val (fs:(string # sx list) list) = MAP (\(f,xs). (f, MAP buriJitLowerStage0$to_val xs)) fs
End

Definition files_ok_def:
 files_ok c (fs:(string # jitval list) list) =
   EVERY (\p. SND (tally c (SND p)) = []) fs
End

Definition code_check_def:
 code_check ws fs =
   case image_of ws of SOME (_,c) => files_ok c fs | NONE => F
End

Definition defname_def:
 defname x = case x of VPair _ (VPair (VSym g) _) => SOME g | _ => NONE
End

Definition fn_clo_def:
 fn_clo c s =
   case tget s (c.c_symcell) of
     NONE => NONE
   | SOME k =>
     case rd (c.c_mem) (c.c_cb + 2 * k + 1) of
       NONE => NONE
     | SOME fv => deref (c.c_mem) (c.c_hb) (c.c_starts) fv 5 6
End

Definition reach_def:
 (reach c 0 v acc = acc) /\
 (reach c (SUC f) v acc =
   case deref (c.c_mem) (c.c_hb) (c.c_starts) v 1 8 of
     NONE => acc
   | SOME a =>
     let cb = get (c.c_mem) (a + 4);
         nk = get (c.c_mem) (a + 5);
         nc = get (c.c_mem) (a + 6)
     in FOLDL (\xs i. reach c f (get (c.c_mem) (c.c_kb + cb + nk + i)) xs)
          (a::acc) (seqN 0 nc))
End

Definition reached_def:
 reached c xs =
   FOLDL (\tr x. case defname x of
     NONE => tr
   | SOME g => case fn_clo c g of
       NONE => tr
     | SOME a => FOLDL (\u b. tset (key b) () u) tr
                   (reach c 64 (get (c.c_mem) (a + 2)) [])) Leaf xs
End

Definition in_tree_def:
 in_tree a tr = (case tget (key a) tr of SOME () => T | NONE => F)
End

Definition sym_list_def:
 sym_list c = symbols (c.c_mem) (c.c_hb) (c.c_starts) (c.c_objs)
End

Definition raw_of_def:
 raw_of c g = case FIND (\(s,k,w). s = g) (sym_list c) of
   SOME (_,_,w) => SOME w | NONE => NONE
End

Definition sealed_bit_def:
 sealed_bit c g = case raw_of c g of SOME w => ODD (w DIV (2 ** 58)) | NONE => F
End

Definition defnames_def:
 defnames xs = FLAT (MAP (\x. case defname x of SOME g => [g] | NONE => []) xs)
End

Definition sealed_by_file_def:
 sealed_by_file c (fs : (string # jitval list) list) =
   MAP (\(fl,xs). let gs = defnames xs in
     (fl,LENGTH gs,LENGTH (FILTER (sealed_bit c) gs))) fs
End

Definition cell_word_def:
 cell_word c k = get (c.c_mem) (c.c_cb + k)
End

Definition slot_kind_def:
 slot_kind v = if tag v = 5 then 0 else if v = 26 then 1 else 2
End

Definition vname_def:
 vname v = case v of
   SOME (VSym p) => MAP (\n. CHR (num_of_binary n MOD 256)) (text_of_sym p)
 | _ => "?"
End

Definition ext_names_s_def:
 ext_names_s = [
  "shen.x.features.cond-expand-macro";
  "shen.x.features.current";
  "shen.x.features.initialise";
  "shen.x.features.add";
  "shen.x.launcher.quiet-load";
  "shen.x.launcher.version-string";
  "shen.x.launcher.help-text";
  "shen.x.launcher.execute-all";
  "shen.x.launcher.eval-string";
  "shen.x.launcher.eval-flag-map";
  "shen.x.launcher.eval-command-h";
  "shen.x.launcher.eval-command";
  "shen.x.launcher.script-command";
  "shen.x.launcher.launch-shen";
  "shen.x.launcher.default-handle-result";
  "shen.x.programmable-pattern-matching.apply-pattern-handlers";
  "shen.x.programmable-pattern-matching.make-stack";
  "shen.x.programmable-pattern-matching.push";
  "shen.x.programmable-pattern-matching.pop-all";
  "shen.x.programmable-pattern-matching.surface-pattern";
  "shen.x.programmable-pattern-matching.surface-pattern-tail";
  "shen.x.programmable-pattern-matching.surface-application";
  "shen.x.programmable-pattern-matching.compile-pattern";
  "shen.x.programmable-pattern-matching.compile-pattern-h";
  "shen.x.programmable-pattern-matching.reduce";
  "shen.x.programmable-pattern-matching.initialise";
  "shen.x.programmable-pattern-matching.register-handler";
  "shen.x.programmable-pattern-matching.findpos";
  "shen.x.programmable-pattern-matching.findpos-h";
  "shen.x.programmable-pattern-matching.remove-nth";
  "shen.x.programmable-pattern-matching.unregister-handler";
  "shen.x.namespaces.initialise";
  "shen.x.namespaces.expand";
  "shen.x.namespaces.header";
  "shen.x.namespaces.add-use";
  "shen.x.namespaces.body-forms";
  "shen.x.namespaces.name?";
  "shen.x.namespaces.external-symbols";
  "shen.x.namespaces.qualify";
  "shen.x.namespaces.qualify-list";
  "shen.x.namespaces.import-name";
  "shen.x.namespaces.member-after";
  "shen.x.expand-dynamic.initialise";
  "shen.x.expand-dynamic.expand-dynamic";
  "shen.x.expand-dynamic.functions-with-lambdas";
  "shen.x.expand-dynamic.expand-declare";
  "shen.x.expand-dynamic.expand-declare/checked";
  "shen.x.expand-dynamic.literal-signature?";
  "shen.x.expand-dynamic.expand-lambda-entries";
  "shen.x.expand-dynamic.expand-lambda-form-entry";
  "shen.x.expand-dynamic.expand-initializer";
  "shen.x.expand-dynamic.expand-initializer-h";
  "shen.x.expand-dynamic.expand-initializer-clause";
  "shen.x.expand-dynamic.literal-in-scope?";
  "shen.x.expand-dynamic.split-defuns-h";
  "shen.x.expand-dynamic.split-defuns";
  "shen.x.expand-dynamic.wrap-in-defun";
  "shen.x.expand-dynamic.to-single-expression";
  "shen.x.type-annotations.annotate-kl";
  "shen.x.type-annotations.function-type";
  "shen.x.type-annotations.reify-type";
  "shen.x.type-annotations.type-table";
  "shen.x.type-annotations.annotate";
  "shen.x.type-annotations.annotate-cases";
  "shen.x.type-annotations.atom-type"]
End

Definition unsealed_defs_def:
 unsealed_defs c xs = FILTER (\g. ~sealed_bit c g) (defnames xs)
End

Definition ext_names_ok_def:
 ext_names_ok un = (MAP text_of_sym un = MAP buriJitMachine$t ext_names_s)
End

Definition sealed_targets_def:
 (sealed_targets 0 k = []) /\
 (sealed_targets (SUC fu) (Code _ _ _ _ _ instructions34 cs _) =
   FLAT (MAP (\i. case i of ICallSealed _ _ f _ => [f]
                         | ITailSealed _ f _ => [f] | _ => []) instructions34) ++
   FLAT (MAP (sealed_targets fu) cs))
End

Definition ext_sites_def:
 ext_sites c un g = case fn_code c g of
   SOME k => LENGTH (FILTER (\f. MEM f un) (sealed_targets 64 k))
 | NONE => 0
End

Datatype:
 census = <| cn_symbols : num; cn_sealed : num; cn_fn_closures : num;
   cn_values_bound : num; cn_codes : num; cn_codes_unreached : num;
   cn_unreached_names : string list; cn_closures : num; cn_clo_in_fn : num;
   cn_clo_in_val : num; cn_clo_other : num; cn_clo_other_reached : num;
   cn_clo_other_captures : num; cn_unsealed_defs : num; cn_ext_names_ok : bool;
   cn_ext_sites : num; cn_ext_callers : num |>
End

Definition census_of_def:
 census_of c xs =
 let syms = sym_list c;
     fncl = FLAT (MAP (\(nm,k,word). let v = cell_word c (2*k+1) in
                        if tag v = 5 then [c.c_hb + woff v] else []) syms);
     valcl = FLAT (MAP (\(nm,k,word). let v = cell_word c (2*k) in
                         if tag v = 5 then [c.c_hb + woff v] else []) syms);
     r = reached c xs;
     un = unsealed_defs c xs;
     codes = FILTER (\(off,ty). ty = 8) c.c_objs;
     unr = FILTER (\(off,ty). ~in_tree (c.c_hb + off) r) codes;
     clos = MAP (\(off,ty). c.c_hb + off) (FILTER (\(off,ty). ty = 6) c.c_objs);
     other = FILTER (\a. ~MEM a fncl) clos
 in
 <| cn_symbols := LENGTH syms;
    cn_sealed := LENGTH (FILTER (\(nm,k,w). (w DIV (2 ** 58)) MOD 2 = 1) syms);
    cn_fn_closures := LENGTH fncl;
    cn_values_bound := LENGTH (FILTER (\(nm,k,word). cell_word c (2*k) <> 26) syms);
    cn_codes := LENGTH codes;
    cn_codes_unreached := LENGTH unr;
    cn_unreached_names := MAP (\(off,ty). vname (dval c 64 (get c.c_mem (c.c_hb + off + 7)))) unr;
    cn_closures := LENGTH clos;
    cn_clo_in_fn := LENGTH fncl;
    cn_clo_in_val := LENGTH valcl;
    cn_clo_other := LENGTH other;
    cn_clo_other_reached := LENGTH (FILTER (\a.
      case deref c.c_mem c.c_hb c.c_starts (get c.c_mem (a+2)) 1 8 of
        SOME b => in_tree b r | NONE => F) other);
    cn_clo_other_captures := LENGTH (FILTER (\a. hsize (get c.c_mem a) <> 0) other);
    cn_unsealed_defs := LENGTH un;
    cn_ext_names_ok := ext_names_ok un;
    cn_ext_sites := FOLDL (\acc n. acc+n) 0 (MAP (ext_sites c un) (defnames xs));
    cn_ext_callers := LENGTH (FILTER (\g. ext_sites c un g <> 0) (defnames xs)) |>
End

Definition name_facts_def:
 name_facts c xs g =
 let k = (case tget g c.c_symcell of
            SOME i => slot_kind (cell_word c (2*i+1)) | NONE => 2);
     m = (case FIND (\x. defname x = SOME g) xs of
            SOME x => SOME (case check_def c x of Match _ => T | _ => F)
          | NONE => NONE)
 in (sealed_bit c g,k,m)
End

Definition code_word_def:
 code_word c g =
 case fn_clo c g of
   SOME a => deref c.c_mem c.c_hb c.c_starts (get c.c_mem (a+2)) 1 8
 | NONE => NONE
End

Definition mut_arity_def:
 mut_arity ws g =
 case image_of ws of
   SOME (_,c) => (case code_word c g of
     SOME a => SOME (tset (key (a+2)) (get c.c_mem (a+2)+1) c.c_mem)
   | NONE => NONE)
 | NONE => NONE
End

Definition mut_byte_def:
 mut_byte ws g =
 case image_of ws of
   SOME (_,c) => (case code_word c g of
     SOME a => (case deref c.c_mem c.c_hb c.c_starts (get c.c_mem (a+8)) 1 2 of
       SOME b => (let w = get c.c_mem (b+1) in
                  SOME (tset (key (b+1)) (if w MOD 4 < 2 then w+2 else w-2) c.c_mem))
     | NONE => NONE)
   | NONE => NONE)
 | NONE => NONE
End

Definition mut_caught_def:
 mut_caught om n xs g =
 case om of
   NONE => F
 | SOME m => (case parse_image m n of
     NONE => F
   | SOME (_,c) => (case FIND (\x. defname x = SOME g) xs of
       SOME x => (case check_def c x of Match _ => F | _ => T)
     | NONE => F))
End

Definition ext_names_def:
 ext_names = MAP buriKLSyntax$of_string ext_names_s
End

(* Source-run premise only, including dynamically evaluated defuns. *)
Definition sealing_exclusion_statement_def:
 sealing_exclusion_statement sealed c0 <=>
 !rho f ps b k s.
   buriJitLowerStep$Sstar sealed c0 <|ctl := Eval rho (EDefun f ps b); kont := k; mem := s|> ==>
   ~MEM f ext_names
End

val goals = [
 ("prim_idx_ok", ``!p. prim_at (prim_idx p) = SOME p``),
 ("prim_eqb_true", ``!a b. prim_eqb a b ==> a = b``),
 ("list_eqb_true", ``!cmp:'a -> 'a -> bool. (!x y. cmp x y ==> x = y) ==>
   !a b. list_eqb cmp a b ==> a = b``),
 ("val_eqb_true", ``!a b. val_eqb a b ==> a = b``),
 ("operand_eqb_true", ``!a b. operand_eqb a b ==> a = b``),
 ("instr_eqb_true", ``!a b. instr_eqb a b ==> a = b``),
 ("entry_eqb_true", ``!a b. entry_eqb a b ==> a = b``),
 ("code_eqb_true", ``!a b. code_eqb a b ==> a = b``),
 ("check_def_sound", ``!c form g. check_def c form = Match g ==>
   ?code k. form = VPair (buriJitMachine$VSym S_defun) (VPair (buriJitMachine$VSym g) (VPair code buriJitMachine$VNil)) /\
            build_code prim_tree 64 code = LOk k /\ fn_code c g = SOME k``),
 ("tally_sound", ``!c fs n. tally c fs = (n,[]) ==>
   n = LENGTH fs /\ (!x. MEM x fs ==> ?g. check_def c x = Match g)``),
 ("code_check_sound", ``!ws fs. code_check ws fs = T ==>
   ?h c. image_of ws = SOME (h,c) /\
     (!fl xs x. MEM (fl,xs) fs ==> MEM x xs ==>
       ?g code k. x = VPair (buriJitMachine$VSym S_defun) (VPair (buriJitMachine$VSym g) (VPair code buriJitMachine$VNil)) /\
                  build_code prim_tree 64 code = LOk k /\ fn_code c g = SOME k)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "list_eqb_true" then 1 else 0)
 then print ("BURI_GOAL JitImage.JitImage." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitImage.JitImage." goals;
val _ = export_theory();
