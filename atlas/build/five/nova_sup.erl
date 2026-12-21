-module(nova_sup).
-behaviour(supervisor).
-export([boot/0,init/1]).
boot() ->
    [Id,Base,Dir] = init:get_plain_arguments(),
    {ok,_} = supervisor:start_link(?MODULE, [list_to_integer(Id),list_to_integer(Base),Dir]),
    receive stop -> halt() end.
init(Args) ->
    {ok, {#{strategy => one_for_one, intensity => 4, period => 10},
          [#{id => member, start => {nova_member,start_link,Args}}]}}.
