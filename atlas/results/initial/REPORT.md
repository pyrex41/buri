# Three-voter Raft on loopback

Six fresh clusters per variant per workload, in all six orders. Medians of six trial statistics. Each paired trial uses the same key, value and operation sequence. Each timing starts before the proposal and stops on a verified committed result. Throughput includes polling. Election, the initial no-op, 16 warm-up writes and final convergence are outside the timer. Results in the JSONL files include every measured latency in ms.

## 60 operations per trial

| Build | ops/s | p50 ms | p95 ms | p99 ms | First quarter p50 ms | Last quarter p50 ms | Loopback KiB | BEAM writes KiB | Retained KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| base | 112.42 | 8.13 | 10.71 | 19.12 | 7.87 | 8.85 | 456.46 | 976.00 | 3.18 |
| compat | 119.00 | 7.83 | 11.84 | 15.21 | 7.60 | 7.96 | 457.37 | 972.00 | 3.28 |
| fast | 289.88 | 3.07 | 5.76 | 8.76 | 3.15 | 3.04 | 161.86 | 980.00 | 17.69 |

Fast vs base gave 2.58× throughput, 46.2% lower p95 and 64.5% less loopback traffic.

## 300 operations per trial

| Build | ops/s | p50 ms | p95 ms | p99 ms | First quarter p50 ms | Last quarter p50 ms | Loopback KiB | BEAM writes KiB | Retained KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| buffered | 92.36 | 10.31 | 15.01 | 18.40 | 8.26 | 12.28 | 3575.51 | 5032.00 | 12.34 |
| compat | 115.75 | 8.17 | 11.53 | 15.25 | 7.87 | 8.51 | 3425.73 | 5036.00 | 12.44 |
| fast | 307.09 | 2.99 | 4.65 | 6.66 | 3.12 | 3.02 | 823.45 | 4890.00 | 73.07 |

Fast vs buffered gave 3.33× throughput, 69.0% lower p95 and 77.0% less loopback traffic.

## How to read the numbers

The short reference uses the unchanged Forge Nova release. The long reference changes only the peer receive buffer to 65536 bytes. See buffered, probe and original-timeout.txt. The old reducer is identical in both runs. Compat is Atlas using the closest legacy policies with the new port and framing. Fast changes several policies together. Differences include runtime engineering and cannot isolate the contribution from specialization alone.

60% puts, 30% logged reads and 10% deletes over 32 integer keys. One outstanding command, a fresh client connection per RPC and 250 microsecond sleep between pending ticket polls. Each run requires an unchanged final leader, exact log length, full convergence and agreement with a local KV model. The tests measure this client and server together on a shared Linux x86-64 host with OTP 27 and two schedulers per VM. They do not measure WAN behavior, throughput at saturation or power-loss durability.

Loopback transmit counters include client polling, TCP overhead and any unrelated loopback activity. BEAM writes are summed Linux /proc/PID/io write_bytes deltas for the three VMs. Block accounting can mask changes in record sizes. Retained sizes include the warm-up and metadata in member directories, excluding VM logs. The unbounded journal retains historical records, including commit updates. The snapshot variant replaces its state file. Neither approach compacts the replicated log.
