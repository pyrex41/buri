%% Linked into an isolated copy of nova_member by the test runner.
check_all() ->
    Root=os:getenv("TEST_ROOT"),
    codec_cases(),
    sockets(),
    test_store(Root),
    replication(Root),
    ok.

reject(F) ->
    case catch F() of {'EXIT',_} -> ok; Other -> error({accepted,Other}) end.

codec_cases() ->
    Keys=[0,999999999,[],[0],[255],lists:seq(0,255),[240,159,140,178]],
    Msgs=[[2,9,1,3,8],[3,9,1],[5,9,1,3],[7,9,1],[11,9,1],[4,9,1,0,[],0,0,0]]++
        [[4,9,1,2,[[9,O,K,V],[8,0,0,0]],1,0,0] || K<-Keys,V<-Keys,O<-lists:seq(0,3)],
    lists:foreach(fun(M) ->
        true=valid(M),
        B=iolist_to_binary(encode([9,1,M])),
        [9,1,M]=decode(B),
        reject(fun()->decode(<<B/binary,1>>) end),
        reject(fun()->decode(binary:part(B,0,byte_size(B)-1)) end)
    end,Msgs),
    lists:foreach(fun(M)->false=valid(M) end,
       [[4,9,1,1,[],0,0,0],[4,9,1,0,[],1,0,0],[5,9,1,-1],
        [4,9,1,1,[[1,1,0,[256]]],0,0,0],[2,9,1,0,1000000000],[6,9,1]]),
    io:format("PASS codec ~p exact frames and malformed cases~n",[length(Msgs)]).

%% A real packet-4 listener, a fake mailbox at the gen_server boundary.
sink(Parent) ->
    receive
        {'$gen_call',From,M} ->
            Parent!{observed,M}, gen_server:reply(From,[1]),sink(Parent);
        stop -> ok
    end.
frame(M) ->
    B=iolist_to_binary(encode(M)),
    <<(byte_size(B)):32,B/binary>>.
received(M) -> receive {observed,X} -> M=X after 3000 -> error(missing_frame) end.
silent() -> receive {observed,X} -> error({unexpected,X}) after 40 -> ok end.
raw(P) ->
    {ok,S}=gen_tcp:connect(?HOST,P,[binary,{active,false},{packet,raw}],1000),S.
sockets() ->
    {ok,L}=gen_tcp:listen(0,[binary,{ip,?HOST},{packet,4},{packet_size,?MAX},{active,false}]),
    {ok,{_,P}}=inet:sockname(L),
    Parent=self(),Sink=spawn_link(fun()->sink(Parent) end),
    IPs=[?HOST,?HOST,{127,0,0,2}],
    spawn_link(fun()->listen(L,Sink,IPs) end),
    A=[9,1,[2,4,1,0,0]], B=[9,1,[7,3,1]],
    Big=[9,1,[4,4,1,24,lists:duplicate(24,[4,1,1,lists:seq(0,255)]),0,0,0]],
    S=raw(P), <<First:2/binary,Rest/binary>>=frame(Big),
    ok=gen_tcp:send(S,First),silent(),
    ok=gen_tcp:send(S,[Rest,frame(B),frame(A),frame(A)]),
    [received(X)||X<-[Big,B,A,A]],
    {ok,<<1:32,1,1:32,1,1:32,1,1:32,1>>}=gen_tcp:recv(S,20,2000),
    gen_tcp:close(S),
    %% Incomplete, oversized, unknown codec, or wrong source IP.
    lists:foreach(fun(Bytes) ->
        X=raw(P), ok=gen_tcp:send(X,Bytes), gen_tcp:shutdown(X,write),
        {error,Why}=gen_tcp:recv(X,0,2000), true=lists:member(Why,[closed,econnreset]), gen_tcp:close(X), silent()
    end,[<<100:32,1,2>>,<<(?MAX+1):32>>,<<1:32,0>>,frame([9,3,[7,4,3]])]),
    Base=P-12,
    W=workers(Base,1,IPs),
    Node=#node{base=Base,id=1,ips=IPs,workers=W},
    deliver(Node,2,encode(A)),received(A),
    transport_specific(Node,Base,IPs,B),
    maps:foreach(fun(_,Worker)->Worker!stop end,W),
    gen_tcp:close(L),Sink!stop,
    io:format("PASS TCP segmentation, coalescing, duplicate order, source and length rejection~n").

-ifdef(STREAM).
transport_specific(_Old,Base,IPs,B) ->
    Node=#node{workers=workers(Base,1,IPs)},
    W=maps:get(2,Node#node.workers),
    true=erlang:suspend_process(W),
    [deliver(Node,2,encode(B))||_<-lists:seq(1,32)],
    dropped=deliver(Node,2,encode(B)),
    {message_queue_len,32}=process_info(W,message_queue_len),
    true=erlang:resume_process(W),
    [received(B)||_<-lists:seq(1,32)],silent(),
    maps:foreach(fun(_,Worker)->Worker!stop end,Node#node.workers),
    %% A peer closes without its acknowledgement. Next send must reconnect.
    {ok,L}=gen_tcp:listen(0,[binary,{ip,?HOST},{packet,4},{active,false}]),
    {ok,{_,PortNo}}=inet:sockname(L),
    Parent=self(),
    spawn_link(fun()->
        {ok,S}=gen_tcp:accept(L), {ok,_}=gen_tcp:recv(S,0,1500),
        gen_tcp:close(S), Parent!lost,
        {ok,S2}=gen_tcp:accept(L), {ok,Bin}=gen_tcp:recv(S2,0,1500),
        B=decode(Bin),ok=gen_tcp:send(S2,<<1>>),Parent!back,gen_tcp:close(S2)
    end),
    Pid=spawn_link(fun()->writer(PortNo-12,1,2,IPs,none) end),
    Pid!{send,encode(B)},receive lost -> ok after 3000 -> error(no_close) end,
    Pid!{send,encode(B)},receive back -> ok after 3000 -> error(no_reconnect) end,
    Pid!stop,gen_tcp:close(L),
    io:format("PASS bounded queue and reconnect after lost receipt~n").
-else.
transport_specific(Node,_,_,B) -> deliver(Node,2,encode(B)),received(B).
-endif.

dir(Root,Name) -> D=filename:join(Root,Name),ok=file:make_dir(D),D.
-ifdef(JOURNAL).
%% The runner intercepts just file:sync/1. Real successful calls still hit disk.
probe_sync(F) ->
    case get(inject) of
        fail -> {error,eio};
        _ -> ok=file:sync(F),self()!synced,ok
    end.
drain() -> receive synced -> drain() after 0 -> ok end.
readback(D) ->
    {S,F}=open_store(D,1),close_store(F),hard(S).
test_store(Root) ->
    D=dir(Root,"wal"), Path=filename:join(D,"journal"),
    A=[1,1,4,7], B=[1,1,5,8], C=[2,2,5,0],
    %% Full-state oracle, independently specified for each incremental write.
    Cases=[{[1,1,0,[],0],0,[]},{[1,1,1,[A],0],0,[A]},
           {[1,1,1,[A],1],1,[]},{[1,1,2,[B,A],1],1,[B]},
           {[2,2,2,[C,A],1],1,[C]},{[2,2,2,[C,A],2],2,[]}],
    {_,F}=open_store(D,1),
    Prefixes=[begin ok=store(F,1,H,K,Added),{ok,Bin}=file:read_file(Path),{byte_size(Bin),H} end
              ||{H,K,Added}<-Cases],
    close_store(F),{ok,All}=file:read_file(Path),
    Size=byte_size(All),
    lists:foreach(fun(N)->
        {Len,Expected}=lists:last([{0,hard(initial())}|[Pair||Pair={End,_}<-Prefixes,End=<N]]),
        ok=file:write_file(Path,binary:part(All,0,N)),
        Expected=readback(D),
        {ok,After}=file:read_file(Path), Len=byte_size(After),
        After=binary:part(All,0,Len)
    end,lists:seq(0,Size)),
    lists:foreach(fun(N)->
        <<Front:N/binary,X,Tail/binary>>=All,
        ok=file:write_file(Path,<<Front/binary,(X bxor 1),Tail/binary>>),
        reject(fun()->readback(D) end)
    end,lists:seq(0,Size-1)),
    ok=file:write_file(Path,All),
    reject(fun()->open_store(D,2) end),
    %% A valid CRC does not authorize a committed-prefix rewrite.
    {_,F2}=open_store(D,1),
    ok=store(F2,1,[2,2,2,[C,B],2],0,[C,B]),close_store(F2),
    reject(fun()->readback(D) end),
    io:format("PASS WAL ~p cut points and ~p single-byte corruptions, identity, prefix~n",[Size+1,Size]),
    barrier(Root).
barrier(Root) ->
    lists:foreach(fun({Name,Msg,Reply,Hard})->
        lists:foreach(fun(Mode)->
            D=dir(Root,Name++atom_to_list(Mode)),
            {S,F}=open_store(D,1),Port=start_port(S),drain(),
            N=#node{state=S,id=1,dir=F,port=Port,workers=#{2=>self(),3=>self()}},
            put(inject,Mode),
            case Mode of
                fail ->
                    case catch step(Msg,N) of {'EXIT',{{badmatch,{error,eio}},_}} -> ok; X -> error({expected_eio,X}) end,
                    receive {send,_}->error(escaped_send) after 0->ok end;
                pass ->
                    step(Msg,N),
                    receive synced->ok; {send,_}->error(send_before_sync) after 500->error(missing_sync) end,
                    receive {send,B}->[9,1,Reply]=decode(iolist_to_binary(B)) after 500->error(no_send) end
            end,
            erase(inject),close_store(F),stop_port(Port),
            case Mode of pass-> Hard=readback(D);fail->ok end
        end,[fail,pass])
    end,[{"vote",[2,1,2,0,0],[3,1,1],[1,2,0,[],0]},
         {"append",[4,1,2,1,[[1,0,0,0]],0,0,0],[5,1,1,1],[1,0,1,[[1,0,0,0]],0]}]),
    io:format("PASS actual sync precedes vote and Append ack, injected EIO suppresses both~n").
-else.
test_store(Root) ->
    D=dir(Root,"snap"),
    {_,F}=open_store(D,1),H=[1,1,1,[[1,0,0,0]],1],
    ok=store(F,1,H,0,[]),{S,_}=open_store(D,1),H=hard(S),
    io:format("PASS snapshot restart~n").
-endif.
start_port(S) ->
    P=open_port({spawn_executable,filename:absname("out/reducer")},[binary,exit_status,use_stdio,{line,?MAX}]),
    [1]=reduce(#node{port=P,id=1},[10,S,[0,0]]),P.
stop_port(P) -> port_close(P),ok.

replication(Root) ->
    Port=start_port(initial()),
    Cases=[{N,K,D,C}||N<-lists:seq(0,8),K<-lists:seq(0,N),D<-lists:seq(0,3),C<-lists:seq(0,N)],
    lists:foreach(fun({N,K,D,C})->
        L=[[X,1,X,X*2]||X<-lists:reverse(lists:seq(1,N))],
        Base=lists:nthtail(N-K,L),
        Old=lists:duplicate(D,[9,1,99,0])++Base,
        Source=#node{id=2,state=[10,2,2,2,N,L,C],matched=#{1=>K}},
        M=wire(1,[4,10,2,N,[],C],Source),
        [4,10,2,N,Patch,C,Prev,PT]=M,
        Prev=expected_prefix(K), N=Prev+length(Patch),
        true=(PT=:=Prev),
        L=Patch++lists:nthtail(length(Old)-Prev,Old),
        L=atlas_log:patch(length(Old),Old,Prev,Patch),
        true=atlas_log:matches(length(Old),Old,Prev,PT),
        true=atlas_log:preserves(length(Old),Old,N,L,Prev),
        S=[10,2,0,2,length(Old),Old,0],
        Node=#node{port=Port,id=1},
        Run=fun(Msg)->
            [1]=reduce(Node,[10,S,[0,0]]),
            [Header,Kept,Added,Marks,Fx]=reduce(Node,Msg),
            {Header,Added++lists:nthtail(length(Old)-Kept,Old),Marks,Fx}
        end,
        Full=Run([4,10,2,N,L,C,0,0]),
        Full=Run(M),
        { [10,2,0,2,_,C],_,[0,0],Effects}=Full,
        true=lists:member([1,2,[5,10,1,N]],Effects)
    end,Cases),
    stop_port(Port),
    io:format("PASS ~p wire + Shen comparisons vs full Append~n",[length(Cases)]),
    repair(Root).
-ifdef(SUFFIX).
expected_prefix(K)->K.
repair(Root) ->
    D=dir(Root,"repair"),{_,F}=open_store(D,1),
    S=[2,2,0,2,1,[[1,1,4,5]],0],
    ok=store(F,1,hard(S),0,[[1,1,4,5]]),
    P=start_port(S),
    N=#node{state=S,id=1,dir=F,port=P,workers=#{2=>self()}},
    #node{state=S}=peer([4,2,2,1,[],0,1,2],N),
    receive {send,B}->[9,1,[11,2,1]]=decode(iolist_to_binary(B)) after 500->error(no_repair) end,
    Leader=[2,1,2,1,1,[[2,1,4,6]],0],
    [1]=reduce(N,[10,Leader,[1,0]]),
    A=peer([11,2,2],N#node{state=Leader,matched=#{2=>1}}),
    [4,2,1,1,[[2,1,4,6]],0,0,0]=wire(2,[4,2,1,1,[],0],A),
    close_store(F),stop_port(P),io:format("PASS prev-term mismatch forces full retransmission~n").
-else.
expected_prefix(_)->0.
repair(_)->ok.
-endif.
