val _ = check_runtime_instances_with
  (funpow 4 RAND_CONV (runtimeSites “exitSites021”) THENC EVAL)
  ("overflow_exit",overflow_exit)
  ("exit_witness",exit_witness) "exit_nonempty";
