-module(nova_member).
-behaviour(gen_server).
-export([start_link/3,init/1,handle_call/3,handle_cast/2,handle_info/2,terminate/2]).
-record(node,{id,base,dir,port,listener,peer_listener,ips,state,until,cut=false,
              workers,matched=#{},repair=#{},bytes=0,frames=0}).
-define(HOST,{127,0,0,1}).
-define(MAX,16777216).
-include("profile.hrl").
-include("storage.hrl").
-include("transport.hrl").
start_link(I,B,D) -> gen_server:start_link(?MODULE,[I,B,D],[]).
now_ms() -> erlang:monotonic_time(millisecond).
deadline() -> now_ms()+?DELAY+rand:uniform(?JITTER).

init([I,B,D]) when I>=1,I=< ?SIZE ->
    ok=filelib:ensure_dir(filename:join(D,"state")),
    %% Reject accidental identity or backend changes before loading anything.
    Profile=term_to_binary({1,?PROFILE,I}),
    Meta=filename:join(D,"profile"),
    case file:read_file(Meta) of
        {ok,Profile} -> ok;
        {error,enoent} ->
            false=filelib:is_file(filename:join(D,"state")),
            false=filelib:is_file(filename:join(D,"journal")),
            ok=file:write_file(Meta,Profile,[exclusive,sync]),sync_dir(D)
    end,
    {ok,LS}=gen_tcp:listen(B+I,[binary,{ip,?HOST},{packet,line},{buffer,8192},{packet_size,?MAX},
                                  {active,false},{reuseaddr,true}]),
    IPs=[begin {ok,Addr}=inet:parse_ipv4_address(Part),Addr end ||
         Part<-string:split(os:getenv("NOVA_PEERS",?DEFAULT_IPS),",",all)],
    ?SIZE=length(IPs),
    {ok,PL}=gen_tcp:listen(B+10+I,[binary,{ip,lists:nth(I,IPs)},{packet,4},
                                  {packet_size,?MAX},{nodelay,true},{active,false},{reuseaddr,true}]),
    Port=open_port({spawn_executable,filename:absname("out/reducer")},
                   [binary,exit_status,use_stdio,{line,?MAX}]),
    {S,Store}=open_store(D,I),
    N=#node{id=I,base=B,dir=Store,port=Port,listener=LS,peer_listener=PL,ips=IPs,
            workers=workers(B,I,IPs),state=S,until=deadline()},
    [1]=reduce(N,[10,S,lists:duplicate(?SIZE-1,0)]),
    Server=self(),
    spawn_link(fun() -> listen(LS,Server,control) end),
    spawn_link(fun() -> listen(PL,Server,IPs) end),
    erlang:send_after(?TICK,self(),tick), {ok,N}.

reduce(#node{port=P,id=I},M) ->
    true=port_command(P,[json:encode([I,M]),10]),
    receive
        {P,{data,{eol,L}}} -> json:decode(binary:replace(L,<<" ">>,<<",">>,[global]));
        {P,{data,{noeol,_}}} -> exit(oversized_reply);
        {P,{exit_status,Status}} -> exit({reducer_exit,Status})
    after 4000 -> exit(reducer_timeout) end.

step(M,N=#node{state=[OT,OV,R,_,Old,Log,OC],id=I,dir=D}) ->
    [[T,V,Role,Leader,Len,C],Keep,Added,Marks,Effects]=reduce(N,M),
    true=(Keep=<Old andalso Keep+length(Added)=:=Len andalso C>=OC andalso C=<Len),
    NewLog=atlas_log:patch(Old,Log,Keep,Added),
    true=(Keep>=OC orelse atlas_log:preserves(Old,Log,Len,NewLog,OC)),
    New=[T,V,Role,Leader,Len,NewLog,C],
    %% A failed write kills this instance and its port. No queued effects are
    %% released until the persistent prefix has reached stable storage.
    Status=case atlas_effects:plan({OT,OV,Old,[],OC},{T,V,Keep,Added,C}) of
        unchanged -> ok;
        persist -> store(D,I,hard(New),Keep,Added)
    end,
    {ready,Released}=atlas_effects:release(Status,Effects),
    Match=case Role of 2 -> maps:from_list(lists:zip(peers(I),Marks)); _ -> #{} end,
    Repair=case M of [5,T,J,_] -> maps:remove(J,N#node.repair); _ -> N#node.repair end,
    N1=lists:foldl(fun effect/2,N#node{state=New,matched=Match,repair=Repair},Released),
    case R=:=2 andalso Role=/=2 of true -> N1#node{until=deadline()}; false -> N1 end.

effect([0],N) -> N#node{until=deadline()};
effect([2],N) -> N;
effect([1,_,_],N=#node{cut=true}) -> N;
effect([1,Dest,Msg],N=#node{id=I}) ->
    lists:foldl(fun(J,A) ->
        Payload=encode([9,I,wire(J,Msg,A)]),
        deliver(A,J,Payload),
        A#node{bytes=A#node.bytes+iolist_size(Payload)+4,frames=A#node.frames+1}
    end,N,[J || J<-peers(I),Dest=:=0 orelse Dest=:=J]).

peer([4,T,Src,_,_,_,K,PT]=M,N=#node{id=I,state=[OT,_,_,_,Len,L,_]}) ->
    case atlas_log:matches(Len,L,K,PT) of
        true -> step(M,N);
        false ->
            A=step([7,T,Src],N),
            effect([1,Src,[11,max(OT,T),I]],A)
    end;
peer([11,T,J],N) ->
    A=step([7,T,J],N),
    A#node{repair=maps:put(J,true,A#node.repair)};
peer(M,N) -> step(M,N).
handle_info(tick,N=#node{state=[_,_,R|_],until=T}) ->
    Next=case R of
        2 -> step([1],N);
        _ -> case now_ms() >= T of true -> step([0],N); false -> N end
    end,
    erlang:send_after(?TICK,self(),tick), {noreply,Next};
handle_info({P,{exit_status,Status}},#node{port=P}=N) -> {stop,{reducer_exit,Status},N};
handle_info(_,N) -> {noreply,N}.
handle_cast(_,N) -> {noreply,N}.
terminate(_,N) -> maps:foreach(fun(_,P)-> P!stop end,N#node.workers), catch close_store(N#node.dir), catch port_close(N#node.port), catch gen_tcp:close(N#node.listener), catch gen_tcp:close(N#node.peer_listener), ok.

valid([2,_,_,Len,Last]) -> natural(Len) andalso natural(Last);
valid([3,_,_]) -> true;
valid([11,_,_]) -> true;
valid([4,_,_,Len,Entries,Commit,Prev,PT]) ->
    natural(Len) andalso natural(Commit) andalso Commit=<Len andalso
    is_list(Entries) andalso natural(Prev) andalso natural(PT) andalso length(Entries)+Prev=:=Len andalso
    lists:all(fun([T,O,K,V]) -> natural(T) andalso natural(O) andalso O=<3
                   andalso datum(K) andalso datum(V); (_) -> false end,Entries);
valid([5,_,_,N]) -> natural(N);
valid([7,_,_]) -> true;
valid(_) -> false.
datum(Bytes) when is_list(Bytes),length(Bytes)=<256 ->
    lists:all(fun(X) -> is_integer(X) andalso X>=0 andalso X=<255 end,Bytes);
datum(N) -> natural(N).
natural(N) -> is_integer(N) andalso N>=0 andalso N<1000000000.

handle_call([5],_,N) -> {reply,[N#node.bytes,N#node.frames],N};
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
        [Term,_,K,_] -> Value=reduce(N,[8,Idx,K]), {reply,[1|Value],N};
        _ -> {reply,[-1],N}
    end;
handle_call([2,_,_],_,N) -> {reply,[0],N};
handle_call([3,Cut],_,N) when is_boolean(Cut) -> {reply,[1],N#node{cut=Cut}};
handle_call([4],_,N) -> {reply,hard(N#node.state),N};
handle_call([9,From,[Kind,T,From|_]=Msg],_,N=#node{id=I,cut=false})
  when is_integer(From),From>=1,From=< ?SIZE,From=/=I,is_integer(Kind),
       Kind>=2,(Kind=<7 orelse Kind=:=11),Kind=/=6,is_integer(T),T>=0 ->
    case natural(T) andalso valid(Msg) of
        true -> {reply,[1],peer(Msg,N)};
        false -> {reply,[],N}
    end;
handle_call(_,_,N) -> {reply,[],N}.
