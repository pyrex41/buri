(* Included after the pinned obligation list and before theory export.
   Only repository-reviewed SML is compiled. Packet returns remain inert. *)
local
  val checked = ref ([] : (string * term) list)
  fun target id = #2 (valOf (List.find (fn (name,_) => name = id) goals))
in
  fun solve id tac =
    let val tm = target id
        val th = prove(tm,tac)
        val tag = Thm.tag th
    in
      if null (hyp th) andalso aconv (concl th) tm andalso
         (Tag.isEmpty tag orelse Tag.isDisk tag) andalso
         not (List.exists (fn (name,_) => name = id) (!checked))
      then (checked := (id,concl th) :: !checked;
            save_thm ("checked_" ^ id,th))
      else raise Fail ("uncertified production conclusion " ^ id)
    end
  fun writeChecked () = buriTerm.emit "Entry021." (rev (!checked))
end;
