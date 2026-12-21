-ifdef(ETF).
encode(M) -> term_to_binary(M).
decode(<<131,Tag,_/binary>>=B) when Tag=/=80 -> 
    {Message,Used}=binary_to_term(B,[safe,used]),
    {complete,Value}=atlas_effects:frame(byte_size(B),Used,Message), Value.
-else.
encode(M) -> json:encode(M).
decode(B) -> json:decode(B).
-endif.

listen(LS,Server,Mode) ->
    case gen_tcp:accept(LS) of
        {ok,Socket} ->
            P=spawn(fun() -> receive ready -> connection(Socket,Server,Mode) after 3000 -> ok end end),
            ok=gen_tcp:controlling_process(Socket,P), P!ready, listen(LS,Server,Mode);
        {error,closed} -> ok;
        Other -> exit(Other)
    end.
connection(S,Server,Mode) ->
    try service(S,Server,Mode) catch _:_ -> ok after gen_tcp:close(S) end.
service(S,Server,control) ->
    {ok,B}=gen_tcp:recv(S,0,2500),
    M=json:decode(B),
    case M of [9|_] -> error(peer_only); _ -> ok end,
    R=gen_server:call(Server,M,5000),
    gen_tcp:send(S,[json:encode(R),10]);
service(S,Server,IPs) ->
    {ok,B}=gen_tcp:recv(S,0,5000),
    [9,I,_]=M=decode(B),
    {ok,{IP,_}}=inet:peername(S), IP=lists:nth(I,IPs),
    [1]=gen_server:call(Server,M,5000),
    ok=gen_tcp:send(S,<<1>>),
    service(S,Server,IPs).

connect(B,I,J,IPs) ->
    case gen_tcp:connect(lists:nth(J,IPs),B+10+J,
        [{ip,lists:nth(I,IPs)},binary,{active,false},{packet,4},{nodelay,true},
         {packet_size,?MAX},{send_timeout,500}],250) of
        {ok,S} -> S;
        _ -> none
    end.
exchange(none,_) -> none;
exchange(S,Payload) ->
    try ok=gen_tcp:send(S,Payload), {ok,<<1>>}=gen_tcp:recv(S,0,900), S
    catch _:_ -> gen_tcp:close(S),none end.

-ifdef(STREAM).
workers(B,I,IPs) ->
    maps:from_list([{J,spawn_link(fun()-> writer(B,I,J,IPs,none) end)} || J<-peers(I)]).
writer(B,I,J,IPs,S) ->
    receive
        {send,Payload} ->
            Socket=case S of none -> connect(B,I,J,IPs); _ -> S end,
            writer(B,I,J,IPs,exchange(Socket,Payload));
        stop -> ok
    end.
deliver(#node{workers=W},J,Payload) ->
    P=maps:get(J,W),
    %% TCP outages must not make the worker mailbox grow indefinitely.
    case atlas_effects:admit(process_info(P,message_queue_len)) of
        true -> P!{send,Payload};
        false -> dropped
    end.
-else.
workers(_,_,_) -> #{}.
deliver(#node{base=B,id=I,ips=IPs},J,Payload) ->
    spawn(fun() -> exchange(connect(B,I,J,IPs),Payload) end).
-endif.

-ifdef(SUFFIX).
prefix(J,#node{matched=M,repair=F}) ->
    case maps:is_key(J,F) of true -> 0; false -> maps:get(J,M,0) end.
-else.
prefix(_,_) -> 0.
-endif.
wire(J,[4,T,I,Len,[],C],N=#node{state=[_,_,_,_,Len,L,_]}) ->
    K=prefix(J,N),
    {Delta,PT}=atlas_log:suffix(Len,L,K),
    [4,T,I,Len,Delta,C,K,PT];
wire(_,Msg,_) -> Msg.
