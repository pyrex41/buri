-define(SIZE, 3).
-define(TICK, 100).
-define(DELAY, 450).
-define(JITTER, 450).
-define(PROFILE, {3,replace}).
-define(DEFAULT_IPS, "127.0.0.1,127.0.0.1,127.0.0.1").
-define(FULL, true).
-define(REPLACE, true).
-define(JSON, true).
-define(ONESHOT, true).
peers(1) -> [2, 3];
peers(2) -> [1, 3];
peers(3) -> [1, 2].
