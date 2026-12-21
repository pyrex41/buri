-module(atlas_laws).
-export([replace_ok/3, suffix_ok/2, matches_ok/2, preserves_ok/3, zero_ok/2, plan_ok/2, release_ok/1, fail_ok/2, frame_ok/3, queue_ok/1, queue_requires/1]).
replace_ok(X,Y,Z) -> atlas_log:patch(2,[X,Y],1,[Z]) =:= [Z,Y].
suffix_ok(X,Y) -> atlas_log:suffix(2,[X,[Y]],1) =:= {[X],Y}.
matches_ok(X,Y) -> atlas_log:matches(2,[X,[Y]],1,Y).
preserves_ok(X,Y,Z) -> atlas_log:preserves(2,[X,Y],2,[Z,Y],1).
zero_ok(X,Y) -> atlas_log:matches(X,Y,0,0).

plan_ok(Old,Patch) ->
    case Old =:= Patch of
        true -> atlas_effects:plan(Old,Patch) =:= unchanged;
        false -> atlas_effects:plan(Old,Patch) =:= persist
    end.
release_ok(Effects) -> atlas_effects:release(ok,Effects) =:= {ready,Effects}.
fail_ok(Reason,Effects) -> atlas_effects:release({error,Reason},Effects) =:= blocked.
frame_ok(Size,Used,Value) ->
    case Size =:= Used of
        true -> atlas_effects:frame(Size,Used,Value) =:= {complete,Value};
        false -> atlas_effects:frame(Size,Used,Value) =:= trailing
    end.
queue_requires(N) -> is_integer(N).
queue_ok(N) -> atlas_effects:admit({message_queue_len,N}) =:= ((N >= 0) and (N =< 31)).
