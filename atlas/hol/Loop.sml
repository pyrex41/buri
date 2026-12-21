(* A recursive family. The data argument s remains a free HOL variable
   through pattern formation, ancestor matching, folding and linking. *)
open LinkTheory alistTheory;
val [mt,sh,pt,dc,ma,ins,acc] =
 map path ["material","shapeof","pattern","decide","matches","instance","accept"];
val qv=“enc [Sym 8;s]”;
val vx=“Sym 36”;
val vs=“enc [Sym 113;^vx]”;
val pats=“enc [^qv;Sym 9]”;
val key=“rootKey s”;
val hist=“enc [^key]”;
val ds=“enc [^qv;^vx]”;
val ed=“enc [Sym 39;^key;enc [^vx];Sym 72]”;
val recCall=“enc [Sym 5;Sym 2;Sym 113;^vx]”;
val sourceExp=“enc [Sym 15;^vx;Sym 113;^recCall]”;
val destExp=“enc [Sym 15;^vx;^qv;^ed]”;
val srcRow=“rowD (Sym 2) ^vs ^sourceExp”;
val dstRow=“rowD ^key (enc [^vx]) ^destExp”;
val flatten = simp [enc_def,rowD_def,rootKey_def];
fun invoke name args v deps =
 let val i=path name
     val tac=case deps of []=>flatten >> direct name
       | _=>mp_tac (LIST_CONJ deps) >> flatten >> step name (length deps)
 in prove(“calls ^i ^args ^v”,tac) handle ex=>(print ("failed at "^name^"\n"); raise ex) end;
val varS=invoke "variable" “[Sym 113;^vs;^pats]” qv
 [invoke "material" “[^qv;Sym 113]” qv []];
val varX=invoke "variable" “[^vx;^vs;^pats]” vx
 [invoke "variable" “[^vx;enc [^vx];enc [Sym 9]]” vx
 [invoke "material" “[Sym 9;^vx]” vx []]];
val pat=invoke "pattern" “[^ds]” pats
 [invoke "shapeof" “[^qv]” qv [],
  invoke "pattern" “[enc [^vx]]” “enc [Sym 9]”
    [invoke "shapeof" “[^vx]” “Sym 9” [],invoke "pattern" “[Nil]” “Nil” []]];
val matchKey=invoke "matches" “[Sym 2;^pats;^hist]” pats
 [invoke "instance" “[^pats;^pats]” “Sym 1”
   [invoke "accept" “[^qv;^qv]” “Sym 1” [],
    invoke "instance" “[enc [Sym 9];enc [Sym 9]]” “Sym 1”
     [invoke "accept" “[Sym 9;Sym 9]” “Sym 1” [],invoke "instance" “[Nil;Nil]” “Sym 1” []]]];
val dropStatic=invoke "actuals" “[^ds;^pats]” “enc [^vx]”
 [invoke "known" “[^qv]” “Sym 1” [],
  invoke "actuals" “[enc [^vx];enc [Sym 9]]” “enc [^vx]”
   [invoke "known" “[Sym 9]” “Sym 0” [],invoke "actuals" “[Nil;Nil]” “Nil” []]];
val folded=invoke "fold" “[Sym 2;^ds;^pats;Sym 72]” ed [dropStatic];
val recur=invoke "enter" “[Sym 2;^ds;^hist]” ed
 [pat,invoke "decide" “[Sym 2;^ds;^pats;^hist]” ed [matchKey,folded]];
val _=save_thm("recursive_fold",recur);
val driveX=invoke "drive" “[^vx;^vs;^pats;^hist]” vx [varX];
val driveS=invoke "drive" “[Sym 113;^vs;^pats;^hist]” qv [varS];
val driveCall=invoke "drive" “[^recCall;^vs;^pats;^hist]” ed
 [invoke "args" “[^vs;^vs;^pats;^hist]” ds
  [driveS,invoke "args" “[enc [^vx];^vs;^pats;^hist]” “enc [^vx]”
    [driveX,invoke "args" “[Nil;^vs;^pats;^hist]” “Nil” []]],recur];
val driveIf=invoke "drive" “[^sourceExp;^vs;^pats;^hist]” destExp
 [driveX,invoke "branch" “[^vx;Sym 113;^recCall;^vs;^pats;^hist]” destExp [driveS,driveCall]];
val pp=“enc [^srcRow]”;
val dd=“enc [^dstRow]”;
val selectIf=invoke "select" “[^pp;^key;^hist]” dstRow
 [INST [“a:datum”|->“Sym 113”,“arg:datum”|->vx] parameters,driveIf];
val child=“enc [enc [^key;^hist]]”;
val rest=invoke "gather" “[Nil;^hist;Nil]” “Nil” [];
val collectX=invoke "collect" “[^vx;^hist;Nil]” “Nil” [];
val gatherX=invoke "gather" “[enc [^vx];^hist;Nil]” “Nil” [collectX,rest];
val edgeChild=invoke "collect" “[^ed;^hist;Nil]” child [gatherX];
val collectIf=invoke "collect" “[^destExp;^hist;Nil]” child
 [invoke "gather" “[enc [^vx;^qv;^ed];^hist;Nil]” child
   [collectX,invoke "gather" “[enc [^qv;^ed];^hist;Nil]” child
     [invoke "collect" “[^qv;^hist;Nil]” “Nil” [],
      invoke "gather" “[enc [^ed];^hist;Nil]” child [edgeChild,
        invoke "gather" “[Nil;^hist;^child]” child []]]]];
val skipped=invoke "work" “[^pp;^child;^dd]” dd
 [invoke "seen" “[^key;^dd]” “Sym 1” [],invoke "work" “[^pp;Nil;^dd]” dd []];
val pushed=invoke "push" “[^pp;^key;Nil;Nil;Nil;^dstRow]” dd [collectIf,skipped];
val todo0=“enc [enc [^key;Nil]]”;
val worked=invoke "work" “[^pp;^todo0;Nil]” dd
 [invoke "seen" “[^key;Nil]” “Sym 0” [],invoke "room" “[^pp;Nil]” “Sym 1” [],selectIf,pushed];
val rawLoop=“enc [^key;^dd]”;
val exact=invoke "main" “[^pp;s]” rawLoop
 [invoke "start" “[^pp;^key]” rawLoop [worked]];
val _=save_thm("recursive_generation",exact);
val _=export_theory();
