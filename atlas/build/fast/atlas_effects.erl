%% Pure decisions on either side of external I/O.
-module(atlas_effects).
-export([plan/2,release/2,frame/3,admit/1]).

plan(Old,Patch) ->
    case Patch =:= Old of true -> unchanged; false -> persist end.

release(ok,Effects) -> {ready,Effects};
release(_,_) -> blocked.

frame(Size,Used,Payload) ->
    case Size =:= Used of true -> {complete,Payload}; false -> trailing end.

admit({message_queue_len,N}) when is_integer(N),N>=0,N<32 -> true;
admit(_) -> false.
