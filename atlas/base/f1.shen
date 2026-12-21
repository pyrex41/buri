(stage.recursive (gate.compiler (gate.policy)) gate.run "gate")
(stage.build (quote.compiler (quote.plan)) quote.run "quote" false)
(stage.recursive (stack.compiler token) stack.run "stack")
