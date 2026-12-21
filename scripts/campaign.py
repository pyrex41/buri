"""Generate scheduling data. No proof acceptance or automatic review."""
from pathlib import Path
import hashlib
import json
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
M = ROOT / 'migration'
edges = {
    'G0': [], 'G1': ['G0'], 'G2': ['G1'], 'G3': ['G1'], 'G4': ['G1'],
    'G5': ['G3','G4'], 'G6': ['G3','G4'],
    'G7': ['G3','G4','G5','G6'], 'G8': ['G2','G7']
}
# Interfaces allow parallel drafting. Edges describe completion prerequisites.
tracks = [
 ('inventory','source-scan objects queries dependencies assumptions generated locals audits counterexamples evidence-boundaries version-deltas recapture'),
 ('semantics','definitions goal-coverage scope-correspondence native-statements independent-review'),
 ('migration','typed-interchange equality induction case-splits planning arithmetic bit-vectors reconstruction historical-parity clean-replay cutover'),
 ('frontend','parse expansion types primitives klambda evaluation-order transformations bytecode image-decode thaw store-satisfiability'),
 ('isa','model-selection instruction-coverage rv64gc-decode memory floating-point atomics abi loader'),
 ('runtime','tagging heap closures globals stack exceptions allocation gc-roots relocation primitive-helpers ffi'),
 ('backend','function-contract baseline-emitter production-validation registers frame-layout branches calls tail-calls slow-paths vector-lanes recursive-linking mixed-calls production-coverage'),
 ('execution','publication cache-sync relocation code-lifetime invalidation stale-pointers write-discipline dynamic-apply interpreter-transitions'),
 ('composition','kernel bootstrap self-compilation artifact-soundness compiler-coverage system-correctness progress resource-adequacy divergence mutations audit fresh-replay ci release')
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot():
    queue = runpy.run_path(str(ROOT/'scripts/hol-queue.py'))
    rows = list(queue['rows']())
    for r in rows:
        if digest(ROOT/r['source']) != r['sha256']:
            raise ValueError('stale source ' + r['source'])
    inputs = ['migration/'+name for name in (
        'sources.json','terms.json','proof-definitions.json','queue.json','core-818.jsonl','jit-818.jsonl',
        'arm-819.jsonl','islaris-819.jsonl','lps-930.jsonl','spike-819.jsonl','probe-819.jsonl','image-818.jsonl','audits-818.jsonl','harness-818.jsonl','recovery-818.jsonl')] + ['docs/SHEN-MACHINE-CODE.md','docs/HOL4-MIGRATION.md',
        'hol4/toolchain.lock.json','ports/shen-jit/v021.lock.json','rocq-packages.lock',
        'scripts/prove','scripts/rocq','migration/list-818.v.in','scripts/hol-queue.py','scripts/declaration-queue.py','scripts/hol-inventory.py','scripts/campaign.py','scripts/source-declarations.py',
        'migration/rv64-static.txt','scripts/rv64-inventory','migration/ISA.md',
        'migration/rv64-errno.json','scripts/rv64-allocator.py','tests/rv64_allocator.py']
    inputs.extend(str(p.relative_to(ROOT)) for p in sorted((ROOT/'hol4').glob('*.sml')))
    inputs.extend(['scripts/check-kl-semantics','scripts/check-hol-module',
                   'migration/stage0-primitives.json','scripts/stage0-primitives.py','tests/shen-jit/stage0_to_rocq.py',
                   'migration/rv64-primitives.json','scripts/rv64-primitives.py','scripts/check-rv64-hol.py','scripts/check-rv64-slots.py','scripts/primitive-hashes.c','migration/review-klbridge.md','migration/review-encoder-frontend.md','migration/review-native-sbcl.md'])
    inputs.extend(['scripts/proof-shards.py','migration/meta-resources.json','shen/typed-proof.shen',
                   'scripts/check-typed-proof','tests/typed-proof.shen'])
    inputs.extend(['migration/ARM-REPLAY.md','scripts/arm-index.py','scripts/arm_queries.py','scripts/check-arm.sh','nix/arm/sail-model.nix','nix/arm/islaris.nix',
                   'scripts/audit-inventory.py','migration/assumptions-818.jsonl','scripts/recover-index.py','scripts/package-rocq-index.py','scripts/check-cost','scripts/check-cost-wave.py','scripts/package-hol-strings.py','migration/wave20.json','migration/wave19.json','tests/cost-negative.shen','tests/cost-invalid-branch.shen'])
    inputs.extend(['migration/RELEASE-TASK.md','scripts/combined-schemes.py','scripts/proof-package.py','scripts/package-runner.py','scripts/check-jit-entry-rv64.py','tests/shen-jit/entry-v021.shen','scripts/check-jit-entry.py','hol4/buriJitSweep021Script.sml','migration/entry-v021.json','migration/entry-v021-reviews.json','migration/rv64-entry.json','migration/rv64-entry.tsv','migration/rv64-exits.tsv','migration/rv64-memory.tsv','scripts/capture-rv64-memory.py','scripts/check-rv64-dispatch.py','docs/shen-jit/dispatch.md'])
    inputs.extend(['scripts/scheme-types.py', 'scripts/l3-work.py'])
    inputs.extend(['migration/allocator-candidates.json', 'migration/allocator-size-candidates.json',
                   'tests/l3_preflight.py'])
    for pattern in ('hol4/allocator/**/*.sml', 'hol4/l3/**/*.sml','migration/l3-*.json','scripts/check-rv64-overlay.py','migration/rv64-overlay.json','hol4/installed/*.sml','scripts/check-installed.py','migration/installed-021.json','scripts/production-wave.py','hol4/production/*.sml','migration/production-wave.json','migration/production-replay.json','migration/inline-model-review.json','docs/shen-jit/scoped-proofs.md','scripts/islaris-capture/*','scripts/lps-capture/*','scripts/spike-capture/*','scripts/spike-observations.py','migration/IMAGE-PROBE.md','migration/scheme-types/*','migration/*.sha256','hol4/cost/*.sml','hol4/cost/*.plan','shen/cost-*.shen'):
        inputs.extend(str(p.relative_to(ROOT)) for p in sorted(ROOT.glob(pattern)))
    tasks = []
    for gate,(owner,names) in zip(edges,tracks,strict=True):
        for name in names.split():
            tasks.append(dict(id=gate+'.'+name,owner=owner,reviewer=None,
                after=edges[gate],state='open',next_action=name,evidence_kind='UNKNOWN',
                replay=None,blocker=None,assumptions=None,artifacts=[]))
    l3 = runpy.run_path(str(ROOT/'scripts/l3-work.py'))
    queue, manifest = l3['inventory']()
    return dict(l3_assignments=list(l3['assignments'](queue, manifest)),
                schema=1,inputs={p:digest(ROOT/p) for p in inputs},tasks=tasks,
                production_model_jobs=runpy.run_path(str(ROOT/'scripts/production-wave.py'))['wave']()[0],
                sources=rows,proof_authority='HOL4',proof_work='blocked_pending_G1')


def main():
    subprocess.run([sys.executable,'scripts/hol-inventory.py'],cwd=ROOT,check=True)
    path = M/'campaign.json'
    data = snapshot()
    if sys.argv[1:] == ['--refresh']:
        old = json.loads(path.read_text())
        if old['inputs'] != data['inputs'] or old['sources'] != data['sources']:
            # Conservatively retain all previous observations under their original digests.
            data['history'] = old.get('history',[]) + [
                dict(inputs=old['inputs'], tasks=[r for r in old['tasks'] if r['state'] != 'open' or r['artifacts']])]
            tmp = path.with_suffix('.tmp')
            tmp.write_text(json.dumps(data,indent=2)+'\n')
            tmp.replace(path)
    elif sys.argv[1:] == ['--init']:
        with path.open('x') as f:
            json.dump(data,f,indent=2)
            f.write('\n')
    elif sys.argv[1:]:
        sys.exit('usage: campaign.py [--init|--refresh]')
    saved = json.loads(path.read_text())
    for key in ('inputs','schema','sources','proof_authority','proof_work','production_model_jobs','l3_assignments'):
        if saved[key] != data[key]:
            sys.exit('stale campaign '+key+'; inspect changes then run --refresh')
    if len(saved['tasks']) != len(data['tasks']):
        sys.exit('incomplete task list')
    for task,template in zip(saved['tasks'],data['tasks']):
        if set(task) != set(template) or any(task[k] != template[k] for k in ('id','after')):
            sys.exit('invalid task '+template['id'])
        if task['state'] not in {'open','active','blocked','review','observed'}:
            sys.exit('invalid planning state')
        if task['state'] == 'observed':
            if not (task['reviewer'] and task['owner'] != task['reviewer'] and
                    task['artifacts'] and task['replay']):
                sys.exit('missing independent review or replay data')
        for artifact in task['artifacts']:
            if digest(ROOT/artifact['path']) != artifact['sha256']:
                sys.exit('stale artifact '+artifact['path'])
    print(len(data['tasks']),'work items;',len(data['sources']),'source rows. Historical gate closed. See production_model_jobs for scoped G1.')


if __name__ == '__main__':
    main()
