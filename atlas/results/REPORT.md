# Three-voter Raft on loopback

Six fresh clusters per variant per workload, in all six orders. Medians of six trial statistics. Each paired trial uses the same key, value and operation sequence. Each timing starts before the proposal and stops on a verified committed result. Throughput includes polling. Election, the initial no-op, 16 warm-up writes and final convergence are outside the timer. Results in the JSONL files include every measured latency in ms.

## 60 operations per trial

| Build | ops/s | p50 ms | p95 ms | p99 ms | First quarter p50 ms | Last quarter p50 ms | Loopback KiB | BEAM writes KiB | Retained KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| base | 109.41 | 8.56 | 12.68 | 16.30 | 8.70 | 9.11 | 468.94 | 972.00 | 3.18 |
| compat | 101.15 | 8.96 | 16.28 | 21.97 | 12.11 | 8.80 | 469.51 | 968.00 | 3.28 |
| fast | 299.56 | 3.17 | 4.95 | 6.85 | 3.45 | 3.14 | 171.01 | 980.00 | 17.69 |

Fast vs base gave 2.74× throughput, 61.0% lower p95 and 63.5% less loopback traffic.

## 300 operations per trial

| Build | ops/s | p50 ms | p95 ms | p99 ms | First quarter p50 ms | Last quarter p50 ms | Loopback KiB | BEAM writes KiB | Retained KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| buffered | 87.31 | 10.90 | 16.82 | 22.23 | 9.16 | 12.34 | 3583.77 | 5004.00 | 12.34 |
| compat | 114.02 | 8.45 | 11.26 | 16.13 | 8.05 | 8.83 | 3477.64 | 5032.00 | 12.44 |
| fast | 279.15 | 3.19 | 5.27 | 8.63 | 3.20 | 3.12 | 822.10 | 4904.00 | 73.23 |

Fast vs buffered gave 3.20× throughput, 68.7% lower p95 and 77.1% less loopback traffic.

## How to read the numbers

The short reference uses the unchanged Forge Nova release. The long reference changes only the peer receive buffer to 65536 bytes. See buffered, probe and original-timeout.txt. The old reducer is identical in both runs. Compat is Atlas using the closest legacy policies with the new port and framing. Fast changes several policies together. Differences include runtime engineering and cannot isolate the contribution from specialization alone.

60% puts, 30% logged reads and 10% deletes over 32 integer keys. One outstanding command, a fresh client connection per RPC and 250 microsecond sleep between pending ticket polls. Each run requires an unchanged final leader, exact log length, full convergence and agreement with a local KV model. The tests measure this client and server together on a shared Linux x86-64 host with OTP 27 and two schedulers per VM. They do not measure WAN behavior, throughput at saturation or power-loss durability.

Loopback transmit counters include client polling, TCP overhead and any unrelated loopback activity. BEAM writes are summed Linux /proc/PID/io write_bytes deltas for the three VMs. Block accounting can mask changes in record sizes. Retained sizes include the warm-up and metadata in member directories, excluding VM logs. The unbounded journal retains historical records, including commit updates. The snapshot variant replaces its state file. Neither approach compacts the replicated log.
