open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory LinkTheory OrderTheory;
val _=new_theory "CoreRead";
(* Interned Nova forms. Symbols denote identifiers directly, independently
   of where their definitions occur. The argument spine has its own sort. *)
Definition pack_def:
 (pack (Var x) = Sym x) ∧
 (pack (Quoted x) = Cell (Sym 8) (Cell x Nil)) ∧
 (pack (More h t) = Cell (pack h) (pack t)) ∧
 (pack (Named i a) = Cell (Sym 5) (Cell (Sym i) (pack a))) ∧
 (pack (Prim p a) = Cell (Sym (opTag p)) (pack a)) ∧
 (pack (IfK g a b) = Cell (Sym 15) (Cell (pack g) (Cell (pack a) (Cell (pack b) Nil)))) ∧
 (pack (SeqK a b) = Cell (Sym 134) (Cell (pack a) (Cell (pack b) Nil))) ∧
 (pack (Lam i (SOME x) b) = Cell (Sym 42) (Cell (Sym x) (Cell (pack b) Nil))) ∧
 (pack (Invoke f a) = Cell (Sym 126) (Cell (pack f) (pack a))) ∧
 (pack _ = Nil)
End
Definition rawCode_def:
 (rawCode [] = Nil) ∧
 (rawCode ((i,ps,e)::rs) =
  Cell (Cell (Sym i) (Cell (paramsD ps) (Cell (pack e) Nil))) (rawCode rs))
End
Definition leftD_def:
 (leftD (Cell a b) = a) ∧ (leftD _ = Nil)
End
Definition rightD_def:
 (rightD (Cell a b) = b) ∧ (rightD _ = Nil)
End
Definition symbolD_def:
 (symbolD (Sym x) = x) ∧ (symbolD _ = 0)
End
Definition fromTag_def:
 fromTag (t:num) =
 if t=19 then HdK else if t=20 then TlK else if t=37 then PairK else
 if t=58 then NumK else if t=7 then ConsK else if t=17 then EqK else
 if t=29 then AddK else if t=62 then SubK else if t=63 then MulK else
 if t=16 then LtK else if t=43 then PerformK else RaiseK
End
Definition readExp_def:
 (readExp 0 tail d = Lit Nil) ∧
 (readExp (SUC n) tail d =
  case d of
    Sym x => Var x
  | Cell h t =>
     (let tag = symbolD h; a = leftD t; rest = rightD t; b = leftD rest;
          read = readExp n F in
       if tail then More (read h) (readExp n T t)
       else if tag = 8 then Quoted a
       else if tag = 5 then Named (symbolD a) (readExp n T rest)
       else if tag = 15 then IfK (read a) (read b) (read (leftD (rightD rest)))
       else if tag = 134 then SeqK (read a) (read b)
       else if tag = 42 then Lam 0 (SOME (symbolD a)) (read b)
       else if tag = 126 then Invoke (read a) (readExp n T rest)
       else Prim (fromTag tag) (readExp n T t))
  | _ => Lit Nil)
End
Definition core_def:
 (core t (Var x) ⇔ ¬t) ∧ (core t (Quoted x) ⇔ ¬t) ∧
 (core t (Lit x) ⇔ t ∧ x=Nil) ∧
 (core t (More h r) ⇔ t ∧ core F h ∧ core T r) ∧
 (core t (Named i a) ⇔ ¬t ∧ core T a) ∧
 (core t (Prim p a) ⇔ ¬t ∧ p ≠ SetK ∧ p ≠ ValueK ∧ core T a) ∧
 (core t (IfK g a b) ⇔ ¬t ∧ core F g ∧ core F a ∧ core F b) ∧
 (core t (SeqK a b) ⇔ ¬t ∧ core F a ∧ core F b) ∧
 (core t (Lam i arg b) ⇔ ¬t ∧ i=0 ∧ IS_SOME arg ∧ core F b) ∧
 (core t (Invoke f a) ⇔ ¬t ∧ core F f ∧ core T a) ∧
 (core t _ ⇔ F)
End
Theorem read_pack:
 ∀e t n. core t e ∧ datum_size (pack e) < n ⇒ readExp n t (pack e) = e
Proof
 Induct >>
 simp [core_def] >>
 rpt gen_tac >>
 rename1 ‘readExp fuel _ _ = _’ >>
 TRY (rename1 ‘IS_SOME arg’ >>
 Cases_on ‘arg’) >>
 TRY (rename1 ‘Prim oper _’ >>
 Cases_on ‘oper’) >>
 Cases_on ‘fuel’ >>
 simp [pack_def,datum_size_def,opTag_def] >>
 simp [readExp_def,symbolD_def,leftD_def,rightD_def,fromTag_def] >>
 strip_tac >>
 simp []
QED
Definition entries_def:
 entries (p:functions) ⇔ EVERY (λ(i,ps,e). core F e) p
End
Definition readRow_def:
 readRow r = let d=leftD (rightD (rightD r)) in
  (symbolD (leftD r),MAP symbolD (argsK (leftD (rightD r))),
   readExp (SUC (datum_size d)) F d)
End
Definition unpack_def:
 unpack d = MAP readRow (argsK d)
End
Theorem params_read:
 ∀ps. MAP symbolD (argsK (paramsD ps)) = ps
Proof Induct >> simp [paramsD_def,argsK_def,symbolD_def]
QED
Theorem table_read:
 ∀p. entries p ⇒ unpack (rawCode p) = p
Proof
 Induct >> simp [entries_def,unpack_def,rawCode_def,argsK_def] >>
 gen_tac >> PairCases_on ‘h’ >> fs [entries_def,unpack_def] >> simp [readRow_def,rawCode_def,argsK_def,leftD_def,rightD_def,symbolD_def,params_read,read_pack]
QED
Definition span_def:
 span e = LENGTH (locations e)
End
Definition labelExp_def:
 (labelExp n (Lam i x b) = Lam n x (labelExp (SUC n) b)) ∧
 (labelExp n (Prim op a) = Prim op (labelExp n a)) ∧
 (labelExp n (Named k a) = Named k (labelExp n a)) ∧
 (labelExp n (More a b) = More (labelExp n a) (labelExp (n+span a) b)) ∧
 (labelExp n (SeqK a b) = SeqK (labelExp n a) (labelExp (n+span a) b)) ∧
 (labelExp n (Invoke a b) = Invoke (labelExp n a) (labelExp (n+span a) b)) ∧
 (labelExp n (IfK g a b) = IfK (labelExp n g) (labelExp (n+span g) a)
    (labelExp (n+span g+span a) b)) ∧
 (labelExp n e = e)
End
Definition labels_def:
 (labels n [] = []) ∧
 (labels n ((i,ps,e)::rows) = (i,ps,labelExp n e)::labels (n+span e) rows)
End
Definition table_def:
 table d = labels 0 (unpack d)
End
Theorem raw_entry:
 entries p ⇒ table (rawCode p) = labels 0 p
Proof simp [table_def,table_read]
QED
val _=export_theory();

