"""Summarize trial medians. Require complete, paired runs in each table."""
from pathlib import Path
from statistics import median
import json
out=Path(__file__).resolve().parent/'results'
print("""# Three-voter Raft on loopback

Six fresh clusters per variant per workload, in all six orders. Medians of six trial statistics. Each paired trial uses the same key, value and operation sequence. Each timing starts before the proposal and stops on a verified committed result. Throughput includes polling. Election, the initial no-op, 16 warm-up writes and final convergence are outside the timer. Results in the JSONL files include every measured latency in ms.
""")
for name,n,ref in [('short',60,'base'),('long',300,'buffered')]:
    rows=list(map(json.loads,(out/(name+'.jsonl')).read_text().splitlines()))
    assert len(rows)==18
    print(f'## {n} operations per trial\n')
    print('| Build | ops/s | p50 ms | p95 ms | p99 ms | First quarter p50 ms | Last quarter p50 ms | Loopback KiB | BEAM writes KiB | Retained KiB |')
    print('|---|'+'---:|'*9)
    data={}
    for label in [ref,'compat','fast']:
        group=[r for r in rows if r['build']==label]
        assert sorted(r['trial'] for r in group)==list(range(6))
        assert all(len(r['latency_ms'])==n==r['ops'] for r in group)
        data[label]=v=[median(r[k] for r in group)/(1024 if j>=6 else 1) for j,k in enumerate(
            ['ops_s','p50_ms','p95_ms','p99_ms','first_ms','last_ms','loopback_tx','beam_write_bytes','retained_bytes'])]
        print('| '+label+' | '+' | '.join(f'{a:.2f}' for a in v)+' |')
    a,b=data[ref],data['fast']
    print(f'\nFast vs {ref} gave {b[0]/a[0]:.2f}× throughput, {100*(1-b[2]/a[2]):.1f}% lower p95 and {100*(1-b[6]/a[6]):.1f}% less loopback traffic.\n')
print("""## How to read the numbers

The short reference uses the unchanged Forge Nova release. The long reference changes only the peer receive buffer to 65536 bytes. See buffered, probe and original-timeout.txt. The old reducer is identical in both runs. Compat is Atlas using the closest legacy policies with the new port and framing. Fast changes several policies together. Differences include runtime engineering and cannot isolate the contribution from specialization alone.

60% puts, 30% logged reads and 10% deletes over 32 integer keys. One outstanding command, a fresh client connection per RPC and 250 microsecond sleep between pending ticket polls. Each run requires an unchanged final leader, exact log length, full convergence and agreement with a local KV model. The tests measure this client and server together on a shared Linux x86-64 host with OTP 27 and two schedulers per VM. They do not measure WAN behavior, throughput at saturation or power-loss durability.

Loopback transmit counters include client polling, TCP overhead and any unrelated loopback activity. BEAM writes are summed Linux /proc/PID/io write_bytes deltas for the three VMs. Block accounting can mask changes in record sizes. Retained sizes include the warm-up and metadata in member directories, excluding VM logs. The unbounded journal retains historical records, including commit updates. The snapshot variant replaces its state file. Neither approach compacts the replicated log.""")
