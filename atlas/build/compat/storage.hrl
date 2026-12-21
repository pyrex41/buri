hard([T,V,_,_,N,L,C]) -> [T,V,N,L,C].
initial() -> [0,0,0,0,0,[],0].
sync_dir(Dir) ->
    {ok,F}=file:open(Dir,[read,raw,directory]),
    ok=file:sync(F),ok=file:close(F).

-ifdef(JOURNAL).
%% Length, complemented length and CRC guard the patch stream. Discard only
%% an incomplete tail. A malformed complete record prevents startup.
open_store(D,I) ->
    Path=filename:join(D,"journal"),
    {ok,F}=file:open(Path,[read,write,raw,binary]),
    try
        sync_dir(D),
        S=recover(F,I,initial()),
        ok=file:truncate(F),ok=file:sync(F),
        {S,F}
    catch Class:Why:Trace ->
        file:close(F), erlang:raise(Class,Why,Trace)
    end.
recover(F,I,S) ->
    {ok,Pos}=file:position(F,cur),
    case file:read(F,12) of
        eof -> S;
        {ok,H} when byte_size(H)<12 -> {ok,_}=file:position(F,Pos), S;
        {ok,<<Len:32,Inv:32,CRC:32>>} when Len bxor Inv =:= 16#ffffffff, Len=< ?MAX ->
            case file:read(F,Len) of
                {ok,B} when byte_size(B)=:=Len ->
                    CRC=erlang:crc32(B),
                    {{1,?PROFILE,I,T,V,N,C,K,Added},Len}=binary_to_term(B,[safe,used]),
                    [OT,OV,_,_,Old,L,OC]=S,
                    true=(is_integer(K) andalso K>=0 andalso K=<Old andalso
                          length(Added)+K=:=N andalso is_integer(C) andalso OC=<C andalso C=<N
                          andalso is_integer(T) andalso T>=OT andalso is_integer(V)
                          andalso V>=0 andalso V=< ?SIZE andalso
                          (T>OT orelse OV=:=0 orelse V=:=OV)),
                    New=atlas_log:patch(Old,L,K,Added),
                    true=(K>=OC orelse atlas_log:preserves(Old,L,N,New,OC)),
                    recover(F,I,[T,V,0,0,N,New,C]);
                eof -> {ok,_}=file:position(F,Pos), S;
                {ok,_} -> {ok,_}=file:position(F,Pos), S
            end
    end.
store(F,I,[T,V,N,_,C],K,Added) ->
    B=term_to_binary({1,?PROFILE,I,T,V,N,C,K,Added}),
    Len=byte_size(B), true=(Len=< ?MAX),
    ok=file:write(F,[<<Len:32,(Len bxor 16#ffffffff):32,(erlang:crc32(B)):32>>,B]),
    ok=file:sync(F).
close_store(F) -> file:close(F).
-else.
open_store(D,I) ->
    S=case file:read_file(filename:join(D,"state")) of
        {error,enoent} -> initial();
        {ok,B} ->
            {1,?PROFILE,I,[T,V,N,L,C]}=binary_to_term(B,[safe]),
            true=(length(L)=:=N andalso C=<N),
            [T,V,0,0,N,L,C]
    end, {S,D}.
store(Dir,I,H,_,_) ->
    Tmp=filename:join(Dir,"next"),
    {ok,F}=file:open(Tmp,[write,binary,raw]),
    ok=file:write(F,term_to_binary({1,?PROFILE,I,H})),
    ok=file:sync(F), ok=file:close(F),
    ok=file:rename(Tmp,filename:join(Dir,"state")),sync_dir(Dir).
close_store(_) -> ok.
-endif.
