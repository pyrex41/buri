(* Prove list indexing in blocks. The ML index chooses which theorem to
   instantiate. TRANS checks every intermediate list and index. *)
local
  val stride = 64
  val hs = List.tabulate(stride,fn i => mk_var("h"^Int.toString i,“:word8”))
  val ls = foldr listSyntax.mk_cons “rest:word8 list” hs
  val expand = map (numLib.num_CONV o numSyntax.term_of_int) (List.tabulate(stride,fn i => i+1))
  val chunk =
     (prove (“EL (n + 64) ^ls = EL n rest”,
             rewrite_tac (EL::TL::ADD_CLAUSES::expand)))
  fun split 0 xs acc = (xs,rev acc)
    | split i xs acc = let val (h,t) = listSyntax.dest_cons xs in split (i-1) t (h::acc) end
  fun instantiate tail heads th =
    INST ((“rest:word8 list” |-> tail)::ListPair.map (fn (v,h) => v |-> h) (hs,heads)) th
  val small = Vector.tabulate (stride,fn i =>
    let val idx = numSyntax.term_of_int i
        val h = List.nth(hs,i)
    in prove (“EL ^idx ^ls = ^h”,rewrite_tac (EL::TL::HD::expand)) end)
  fun atIndex k xs =
    if k < stride then
      (let val (tail,heads) = split stride xs []
      in instantiate tail heads (Vector.sub(small,k)) end
      handle HOL_ERR _ => EVAL (listSyntax.mk_el (numSyntax.term_of_int k,xs)))
    else let val (tail,heads) = split stride xs []
             val t = INST [“n:num” |-> numSyntax.term_of_int (k-stride)] chunk
             val th = CONV_RULE (LAND_CONV (RATOR_CONV (RAND_CONV EVAL))) t
         in TRANS (instantiate tail heads th) (atIndex (k-stride) tail) end
  fun fastEL tm =
    let val (n,l) = listSyntax.dest_el tm
    in atIndex (numSyntax.int_of_term n) l end
in
  fun runtimeSites predicate tm =
    let val image = mk_var("image",“:word8 list”)
        val sites = computeLib.RESTR_EVAL_CONV [“EL”] (mk_comb(predicate,image))
        val th = INST [image |-> rand tm] sites
        val _ = if aconv (lhs (concl th)) tm then () else raise Fail "unexpected site predicate"
    in CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV fastEL THENC EVAL)) th end
end;
