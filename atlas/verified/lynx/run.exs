Mix.start()
laws = for {name,vars} <- [replace: [:x,:y,:z], suffix: [:x,:y], matches: [:x,:y], preserves: [:x,:y,:z], zero: [:x,:y], plan: [:a,:b], release: [:x], fail: [:x,:y], frame: [:a,:b,:x], queue: [:n]] do
  law = %{name: {name, Enum.map(vars, &Lynx.var/1)}, ensures: :"#{name}_ok",
    proof: File.read!("proofs/#{name}.lean")}
  if name == :queue, do: Map.put(law,:requires,:queue_requires), else: law
end
reports=Lynx.verify(:atlas_laws, laws, cache: false, postlude: "postlude", debug: :lean, debug_dir: "generated",
 options: [maxHeartbeats: 4000000, maxRecDepth: 5000])
for r <- reports do
  IO.puts("#{r.module} #{r.status}")
  for th <- r.theorems, do: IO.puts("  verified #{th.name}")
  for d <- r.diagnostics, d.severity == :error, do: IO.inspect({d[:line],d.message},limit: :infinity,printable_limit: :infinity)
end
unless Enum.sort(Enum.map(reports, & &1.module)) == Enum.sort(~w(Erlang.lists Erlang.atlas_log Erlang.atlas_effects Erlang.atlas_laws Atlas Erlang.atlas_laws._laws)) and Enum.all?(reports,&(&1.status == :ok and !&1.cached)), do: System.halt(1)
