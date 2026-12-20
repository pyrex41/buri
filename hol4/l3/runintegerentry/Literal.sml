val _ = check_runtime_instances_with
  (funpow 4 RAND_CONV (runtimeSites “integerSites021”) THENC EVAL)
  ("overflow_integer",overflow_integer)
  ("integer_witness",integer_witness) "integer_nonempty";
