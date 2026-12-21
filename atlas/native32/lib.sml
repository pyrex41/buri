val pack=Define ‘packU n= ECall [10;n] [ECall [0] [EVar [0];ECall [0] [EVar [1];ECall [0] [EVar [2];ENil]]]]’;
val fnBody=Define ‘fnU=EIf (ECall [1] [EVar [0];ESym (of_string "cc.collect")])
 (ECall (of_string "cc.collect") [])
 (EIf (ECall [1] [EVar [0];ESym (of_string "cc.select")]) (ECall (of_string "cc.select") []) (ECond []))’;
val memBody=Define ‘memU=EIf (ECall [4] [EVar [1]])
 (EIf (ECall [1] [EVar [0];ECall [2] [EVar [1]]]) (EBool T)
 (ECall (of_string "element?") [EVar [0];ECall [3] [EVar [1]]])) (EBool F)’;
val lenBody=Define ‘lenU=EIf (ECall [4] [EVar [0]])
 (ECall [6] [ENum (NInt 1);ECall (of_string "length") [ECall [3] [EVar [0]]]]) (ENum (NInt 0))’;
val mapBody=Define ‘mapU=EIf (ECall [1] [EVar [1];ENil]) ENil
 (ECall [0] [EApp (EVar [0]) [ECall [2] [EVar [1]]];
 ECall (of_string "map") [EVar [0];ECall [3] [EVar [1]]]])’;
val library=Define ‘libU=[
 (of_string "fn",FUser [[0]] fnU);
 (of_string "cc.collect",FUser [[0];[1];[2]] (packU 28));
 (of_string "cc.select",FUser [[0];[1];[2]] (packU 22));
 (of_string "cons",FPrim PCons);(of_string "=",FPrim PEqual);
 (of_string "cons?",FPrim PConsP);(of_string "hd",FPrim PHd);
 (of_string "tl",FPrim PTl);(of_string "<",FPrim PLt);
 (of_string "element?",FUser [[0];[1]] memU);
 (of_string "length",FUser [[0]] lenU);
 (of_string "not",FUser [[0]] (EIf (EVar [0]) (EBool F) (EBool T)));
 (of_string "map",FUser [[0];[1]] mapU)]’;
val imported=Define ‘defsU=MAP (λ(f,ps,b). (f,FUser ps b)) (THE checkerN)’;
val expanded=REWRITE_CONV [imported,captured,optionTheory.THE_DEF,MAP] “defsU”;
