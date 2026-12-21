%% Newest-first logs. The caller supplies the stored length and a validated
%% oldest-prefix count. This module has no process, file, socket or port access.
-module(atlas_log).
-export([patch/4,suffix/3,matches/4,preserves/5]).

patch(OldSize,Old,Keep,Added) when Keep>=0,Keep=<OldSize ->
    Added++lists:nthtail(OldSize-Keep,Old).

suffix(Size,Log,Keep) when Keep>=0,Keep=<Size ->
    {Delta,Prefix}=lists:split(Size-Keep,Log),
    case Prefix of
        [] -> {Delta,0};
        [[Term|_]|_] -> {Delta,Term}
    end.

matches(_,_,0,Term) -> Term=:=0;
matches(Size,Log,Keep,Term) when Keep>0,Keep=<Size ->
    hd(lists:nth(Size-Keep+1,Log))=:=Term;
matches(_,_,_,_) -> false.

preserves(OldSize,Old,Size,New,Committed) when Committed>=0,Committed=<OldSize,Committed=<Size ->
    lists:nthtail(Size-Committed,New)=:=lists:nthtail(OldSize-Committed,Old);
preserves(_,_,_,_,_) -> false.
