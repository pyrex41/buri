val _ = check_runtime_bytes
  ("overflow_text","overflow-message.bin",17,“overflowText021”);
val _ = check_runtime_instances_with
  (funpow 4 RAND_CONV (runtimeSites “raiseSites021”) THENC EVAL)
  ("overflow_raise",overflow_raise)
  ("raise_witness",raise_witness) "raise_nonempty";
