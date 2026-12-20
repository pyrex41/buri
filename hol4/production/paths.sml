open integerTheory intLib;
val _ = numLib.prefer_num();
val path_examples021 = prove(
  “!path sub. example021 path sub
     (case path of LeftTag => 29w | BothTags => 29w
       | AboveMax => 0x7ffffffffffffffcw | BelowMin => 0x8000000000000000w
       | _ => 28w)
     (case path of RightTag => 9w | BothTags => 9w
       | AboveMax => (if sub then 0xfffffffffffffff8w else 8w)
       | BelowMin => (if sub then 8w else 0xfffffffffffffff8w)
       | _ => 8w)
     (if path = WrongCount then 0w else 2w)”,
  Cases >> Cases >> EVAL_TAC);
val _ = solve "path_witness"
  (metis_tac [path_examples021, example021_def]);
