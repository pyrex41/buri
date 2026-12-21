val _ = solve "allocator_size_limit_word_projection"
 (simp [allocatorSizeLimit021_def,allocatorSizeLimitWord021_def] >> EVAL_TAC);

val _ = solve "allocator_size_received_word_wrap_witness"
 (qexists_tac `2 ** 64` >>
  simp [allocatorSizeReceivedRequest021_def] >> EVAL_TAC);
