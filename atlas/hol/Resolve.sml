open LinkTheory BridgeTheory MachineTheory;
fun num i=numSyntax.term_of_int i;
fun args t=snd(strip_comb t);
fun rule th =
 let val (qs,_)=strip_forall(concl th)
     val th0=SPEC_ALL th
 in fn ts=>INST (ListPair.mapEq(fn(q,t)=> q |-> t)(qs,ts)) th0 end;
fun useRule th ts ps=MP (rule th ts) (LIST_CONJ ps);
fun hdD t=rand(rator t);
fun tlD t=rand t;
fun two t=hdD(tlD t);
fun three t=two(tlD t);
fun unlist t=if cell t then hdD t::unlist(tlD t) else if aconv t “Nil” then [] else raise Fail "dotted list";
val skip=fn (k,j,rest,x,i)=>INST [“k:datum”|->k,“j:num”|->j,“rest:addressBook”|->rest,
                                     “x:datum”|->x,“i:num”|->i] skip_key;
fun resolve name ir =
 let val value=raw name
     val _=print ("RAW "^name^"\n")
     val defs=unlist(two value)
     val rows=fst(listSyntax.dest_list(rhs(concl ir)))
     val count=length rows
     val keys=map hdD defs
     val book=listSyntax.mk_list(Lib.mapi(fn i=>fn k=>pairSyntax.mk_pair(k,num i)) keys,“:datum # num”)
     fun addr j =
       let val x=List.nth(keys,j)
           val i=num j
           fun walk t=
             let val (a,rest)=listSyntax.dest_cons t
                 val (k,pos)=pairSyntax.dest_pair a
             in if aconv pos i then INST[“k:datum”|->x,“i:num”|->i,“rest:addressBook”|->rest] first_key
                else let val prev=walk rest in MP (MP (skip(k,pos,rest,x,i)) (neq x k)) prev end end
           val _=if j mod 250=0 then print ("ADDRESS "^name^" "^Int.toString j^"\n") else ()
       in walk book end
     val table=Vector.tabulate(count,addr)
     fun get i=Vector.sub(table,numSyntax.int_of_term i)
     val _=print ("RESOLVED "^name^"\n")
     fun exp e a= case decomp e of
       ("Var",[x])=>rule relates_var [book,x]
     | ("Quoted",[x])=>rule relates_quote [book,x]
     | ("Lit",_)=>rule relates_empty [book]
     | ("More",[h,t])=>useRule relates_more [book,hdD a,tlD a,h,t] [exp h (hdD a),exp t (tlD a)]
     | ("Prim",[p,t])=>useRule relates_prim [book,tlD a,t,p,rand(hdD a)]
           [exp t (tlD a),EVAL “opTag ^p”]
     | ("View",[h])=>useRule relates_view [book,three a,h,two a] [exp h (three a)]
     | ("Edge",[i,t])=>
         let val r=rand(three(tlD a))
         in useRule relates_edge [book,three a,t,i,two a,r]
            [get i,exp t (three a),EQT_ELIM(EVAL “MEM ^r [32;72;82]”)] end
     | ("IfK",[g,h,t])=>useRule relates_cond [book,two a,three a,three(tlD a),h,g,t]
          [exp g (two a),exp h (three a),exp t (three(tlD a))]
     | ("SeqK",[h,t])=>useRule relates_seq [book,two a,three a,t,h] [exp h (two a),exp t (three a)]
     | ("Invoke",[h,t])=>useRule relates_invoke [book,two a,tlD(tlD a),h,t] [exp h (two a),exp t (tlD(tlD a))]
     | ("Lam",[site,opt,b])=>useRule relates_lam [book,three a,b,site,rand opt] [exp b (three a)]
     | _=>raise Fail "invalid stage expression"
     val base=rule rowsD_nil [book,num count]
     fun cons ((d,r),prev)=
       let val (i,rest)=pairSyntax.dest_pair r
           val (ps,e)=pairSyntax.dest_pair rest
           val old=args(concl prev)
           val th=INST [“i:num”|->i] (SPEC_ALL rowsD_cons)
           val th'=CONV_RULE (LAND_CONV (RAND_CONV (RAND_CONV (RAND_CONV
                     (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV))))))) th
           val inst=INST [“tab:addressBook”|->book,“a:datum”|->three d,“args:datum”|->two d,
                 “book:addressBook”|->List.nth(old,1),“ds:datum”|->List.nth(old,3),
                 “e:expr”|->e,“key:datum”|->hdD d,“ps:num list”|->ps,“rows:functions”|->List.last old] th'
       in MP inst (LIST_CONJ [get i,EVAL “paramsD ^ps”,exp e (three d),prev]) end
     val all=foldr cons base (ListPair.zipEq(defs,rows))
     val _=print ("RELATED "^name^"\n")
     val idx=num(valOf(List.find (fn j=>aconv (List.nth(keys,j)) (hdD value)) (List.tabulate(count,I))))
     val done=MP (MP (INST [“tab:addressBook”|->book,“key:datum”|->hdD value,
                         “entry:num”|->idx,“ds:datum”|->two value,“ir:functions”|->rhs(concl ir)] link_intro) (get idx)) all
     val link=CONV_RULE(RAND_CONV(REWR_CONV(SYM ir)))done
 in ignore(save_thm(name^"_linked",link));print("LINKED "^name^"\n") end;
