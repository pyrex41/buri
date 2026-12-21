-define(SIZE, 7).
-define(TICK, 100).
-define(DELAY, 450).
-define(JITTER, 450).
-define(PROFILE, {7,journal}).
-define(DEFAULT_IPS, "127.0.0.1,127.0.0.1,127.0.0.1,127.0.0.1,127.0.0.1,127.0.0.1,127.0.0.1").
-define(SUFFIX, true).
-define(JOURNAL, true).
-define(JSON, true).
-define(STREAM, true).
peers(1) -> [2, 3, 4, 5, 6, 7];
peers(2) -> [1, 3, 4, 5, 6, 7];
peers(3) -> [1, 2, 4, 5, 6, 7];
peers(4) -> [1, 2, 3, 5, 6, 7];
peers(5) -> [1, 2, 3, 4, 6, 7];
peers(6) -> [1, 2, 3, 4, 5, 7];
peers(7) -> [1, 2, 3, 4, 5, 6].
