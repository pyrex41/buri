%% One VM and one closed Shen port per member. Loopback, trusted peers.
-module(nova_member).
-behaviour(gen_server).
-export([start_link/3,init/1,handle_call/3,handle_cast/2,handle_info/2,terminate/2]).
-record(node,{id,base,dir,port,listener,peer_listener,ips,state,until,cut=false}).
-define(HOST,{127,0,0,1}).
-define(MAX,16777216).
start_link(I,B,D) -> gen_server:start_link(?MODULE,[I,B,D],[]).
now_ms() -> erlang:monotonic_time(millisecond).
deadline() -> now_ms() + 450 + rand:uniform(450).
hard([T,V,_,_,N,L,C]) -> [T,V,N,L,C].
load(D,I) ->
    case file:read_file(filename:join(D,"state")) of
        {error,enoent} -> [0,0,0,0,0,[],0];
        {ok,Bin} ->
            {1,I,[T,V,N,L,C]} = binary_to_term(Bin,[safe]),
            true = (length(L) =:= N andalso C =< N),
            [T,V,0,0,N,L,C]
    end.
store(Dir,I,H) ->
    Tmp=filename:join(Dir,"next"),
    {ok,F}=file:open(Tmp,[write,binary,raw]),
    ok=file:write(F,term_to_binary({1,I,H})),
    ok=file:sync(F), ok=file:close(F),
    ok=file:rename(Tmp,filename:join(Dir,"state")),
    {ok,Folder}=file:open(Dir,[read,raw,directory]),
    ok=file:sync(Folder), ok=file:close(Folder).
init([I,B,D]) when I>=1,I=<3 ->
    ok=filelib:ensure_dir(filename:join(D,"state")),
    {ok,LS}=gen_tcp:listen(B+I,[binary,{ip,?HOST},{packet,line},{packet_size,?MAX},
                                  {active,false},{reuseaddr,true}]),
    IPs=[begin {ok,Addr}=inet:parse_ipv4_address(Part), Addr end ||
         Part<-string:split(os:getenv("NOVA_PEERS","127.0.0.1,127.0.0.1,127.0.0.1"),",",all)],
    3=length(IPs),
    {ok,PL}=gen_tcp:listen(B+10+I,[binary,{ip,lists:nth(I,IPs)},{packet,line},{buffer,65536},
                                  {packet_size,?MAX},{active,false},{reuseaddr,true}]),
    Port=open_port({spawn_executable,filename:absname("out/reducer")},
                   [binary,exit_status,use_stdio,{line,?MAX}]),
    Server=self(),
    spawn_link(fun() -> listen(LS,Server,control) end),
    spawn_link(fun() -> listen(PL,Server,IPs) end),
    erlang:send_after(50,self(),tick),
    {ok,#node{id=I,base=B,dir=D,port=Port,listener=LS,peer_listener=PL,ips=IPs,state=load(D,I),until=deadline()}}.

listen(LS,Server,Mode) ->
    case gen_tcp:accept(LS) of
        {ok,Socket} ->
            P=spawn(fun() -> receive ready -> connection(Socket,Server,Mode) after 3000 -> ok end end),
            ok=gen_tcp:controlling_process(Socket,P), P!ready, listen(LS,Server,Mode);
        {error,closed} -> ok;
        Other -> exit(Other)
    end.
connection(Socket,Server,Mode) ->
    try
        {ok,Line}=gen_tcp:recv(Socket,0,2500),
        Msg=json:decode(Line),
        case {Mode,Msg} of
            {control,[9|_]} -> error(peer_only);
            {control,_} -> ok;
            {IPs,[9,From,_]} ->
                {ok,{IP,_}}=inet:peername(Socket),
                IP=lists:nth(From,IPs)
        end,
        Reply=gen_server:call(Server,Msg,5000),
        gen_tcp:send(Socket,[json:encode(Reply),10])
    catch _:_ -> ok
    after gen_tcp:close(Socket) end.
send(B,I,To,M,IPs) ->
    spawn(fun() ->
        case gen_tcp:connect(lists:nth(To,IPs),B+10+To,[{ip,lists:nth(I,IPs)},binary,{active,false},{packet,line},{send_timeout,250}],250) of
            {ok,S} -> gen_tcp:send(S,[json:encode([9,I,M]),10]),
                      gen_tcp:recv(S,0,500), gen_tcp:close(S);
            _ -> ok
        end end).
reduce(#node{port=P,id=I,state=S},M) ->
    true=port_command(P,[json:encode([I,S,M]),10]),
    receive
        {P,{data,{eol,L}}} -> json:decode(binary:replace(L,<<" ">>,<<",">>,[global]));
        {P,{data,{noeol,_}}} -> exit(oversized_reply);
        {P,{exit_status,Status}} -> exit({reducer_exit,Status})
    after 4000 -> exit(reducer_timeout) end.

step(M,N=#node{state=S,id=I,dir=D}) ->
    [New,Effects]=reduce(N,M),
    Hard=hard(New),
    %% Persist *all* changes, including step-down and commit-only transitions.
    %% No external effect or client result may escape before the sync.
    case Hard =:= hard(S) of true -> ok; false -> store(D,I,Hard) end,
    N1=lists:foldl(fun effect/2,N#node{state=New},Effects),
    case {lists:nth(3,S),lists:nth(3,New)} of
        {2,Role} when Role=/=2 -> N1#node{until=deadline()};
        _ -> N1
    end.
effect([0],N) -> N#node{until=deadline()};
effect([2|H],N) -> H=hard(N#node.state), N;
effect([1,_,_],N=#node{cut=true}) -> N;
effect([1,Dest,Msg],N=#node{id=I,base=B}) ->
    [send(B,I,J,Msg,N#node.ips) || J <- [1,2,3],J=/=I,(Dest=:=0 orelse Dest=:=J)], N.

handle_info(tick,N=#node{state=[_,_,R|_],until=T}) ->
    Next=case R of
        2 -> step([1],N);
        _ -> case now_ms() >= T of true -> step([0],N); false -> N end
    end,
    erlang:send_after(100,self(),tick), {noreply,Next};
handle_info({P,{exit_status,Status}},#node{port=P}=N) -> {stop,{reducer_exit,Status},N};
handle_info(_,N) -> {noreply,N}.
handle_cast(_,N) -> {noreply,N}.
terminate(_,N) -> catch port_close(N#node.port), catch gen_tcp:close(N#node.listener), catch gen_tcp:close(N#node.peer_listener), ok.

valid([2,_,_,Len,Last]) -> natural(Len) andalso natural(Last);
valid([3,_,_]) -> true;
valid([4,_,_,Len,Entries,Commit]) ->
    natural(Len) andalso natural(Commit) andalso Commit=<Len andalso
    is_list(Entries) andalso length(Entries)=:=Len andalso
    lists:all(fun([T,O,K,V]) -> natural(T) andalso natural(O) andalso O=<3
                   andalso datum(K) andalso datum(V); (_) -> false end,Entries);
valid([5,_,_,N]) -> natural(N);
valid([7,_,_]) -> true;
valid(_) -> false.
datum(Bytes) when is_list(Bytes),length(Bytes)=<256 ->
    lists:all(fun(X) -> is_integer(X) andalso X>=0 andalso X=<255 end,Bytes);
datum(N) -> natural(N).
natural(N) -> is_integer(N) andalso N>=0 andalso N<1000000000.

handle_call([0],_,N=#node{id=I,state=[T,V,R,L,Len,_,C]}) ->
    {reply,[I,T,V,R,L,Len,C,N#node.cut],N};
handle_call([1,Op,K,V],_,N=#node{state=[T,_,2,_,Len,_,_]})
  when is_integer(Op),Op>=1,Op=<3 ->
    case datum(K) andalso datum(V) of
        true ->
            Next=step([6,[Op,K,V]],N),
            {reply,[1,T,Len+1],Next};
        false -> {reply,[],N}
    end;
handle_call([1,_,_,_],_,N) -> {reply,[0,lists:nth(4,N#node.state)],N};
handle_call([2,Term,Idx],_,N=#node{state=[_,_,_,_,Size,Log,C]})
  when is_integer(Idx),Idx>0,Idx=<C ->
    case lists:nth(Size-Idx+1,Log) of
        [Term,_,K,_] -> [Value,[]]=reduce(N,[8,Idx,K]), {reply,[1|Value],N};
        _ -> {reply,[-1],N}
    end;
handle_call([2,_,_],_,N) -> {reply,[0],N};
handle_call([3,Cut],_,N) when is_boolean(Cut) -> {reply,[1],N#node{cut=Cut}};
handle_call([4],_,N) -> {reply,hard(N#node.state),N};
handle_call([9,From,[Kind,T,From|_]=Msg],_,N=#node{id=I,cut=false})
  when is_integer(From),From>=1,From=<3,From=/=I,is_integer(Kind),
       Kind>=2,Kind=<7,Kind=/=6,is_integer(T),T>=0 ->
    case natural(T) andalso valid(Msg) of
        true -> {reply,[1],step(Msg,N)};
        false -> {reply,[],N}
    end;
handle_call(_,_,N) -> {reply,[],N}.
