"""Run ten independent synthetic searches, then replay inert steps in fresh HOL4."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
THEORY = ROOT/'hol4/cost/buriCostWaveScript.sml'
PLANNER = Path(os.environ.get('ANVIL_PROVER', ROOT.parent/'ANVIL/build/prover')).resolve()
SHEN = [ROOT/'shen/cost-replay.shen', ROOT/'shen/cost-wave.shen']


def digest(data):
    return hashlib.sha256(data).hexdigest()


def search(base, i):
    work = base/str(i)
    work.mkdir()
    args = [PLANNER,'eval','-l',SHEN[0],'-l',SHEN[1],'-e',f'(buri.wave.run {i})']
    with (work/'search.log').open('wb') as log:
        subprocess.run(args,cwd=work,stdout=log,stderr=subprocess.STDOUT,timeout=60,check=True)
    data = (work/'search.log').read_bytes()
    if (b'Tarver (datatype plan) typecheck passed' not in data
            or not (work/'proof.txt').stat().st_size):
        raise ValueError(f'missing search evidence for {i}')
    hints = b''.join(line[5:] for line in data.splitlines(True) if line.startswith(b'WAVE '))
    if not 0 < len(hints) <= 4096:
        raise ValueError(f'missing or oversized plan for {i}')
    (work/'candidate.plan').write_bytes(hints)
    return hints


def replay(work, plans, rejection=None):
    work.mkdir()
    (work/THEORY.name).write_bytes(THEORY.read_bytes())
    for i,data in enumerate(plans,1):
        (work/f'case{i}.plan').write_bytes(data)
    with (work/'hol.log').open('wb') as log:
        result = subprocess.run([ROOT/'scripts/hol4','-j1','buriCostWaveTheory.uo'],
                                cwd=work,stdout=log,stderr=subprocess.STDOUT,timeout=90)
    if rejection:
        if result.returncode == 0 or rejection not in (work/'hol.log').read_bytes():
            raise ValueError('unexpected mutation result in '+str(work))
    else:
        result.check_returncode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offline',action='store_true')
    args = parser.parse_args()
    (ROOT/'_build').mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix='cost-wave.',dir=ROOT/'_build'))
    print(out,flush=True)
    if args.offline:
        plans = [(THEORY.parent/f'case{i}.plan').read_bytes() for i in range(1,11)]
    else:
        with ThreadPoolExecutor(max_workers=10) as pool:
            plans = list(pool.map(lambda i: search(out,i),range(1,11)))
    replay(out/'replay',plans)
    for label,index,mutation,reason in [
        ('missing',6,b'CONG a c\n',b'WAVE_MISSING_PREMISE'),
        ('wrong',1,b'SYM a b\nSYM b a\n',b'WAVE_WRONG_TARGET'),
        ('unknown',1,b'ORACLE\n',b'WAVE_BAD_RULE'),
        ('empty',1,b'',b'WAVE_BAD_SIZE')]:
        changed = plans.copy()
        changed[index-1] = mutation
        replay(out/label,changed,reason)
    hol = Path(os.environ.get('HOL4_ROOT', ROOT/'.tools/hol4-k14')).resolve()
    summary = dict(hol_root=str(hol),holmake_sha256=digest((hol/'bin/Holmake').read_bytes()),
                   lock_sha256=digest((ROOT/'hol4/toolchain.lock.json').read_bytes()),
                   scope='synthetic',historical_proof='UNKNOWN',offline=args.offline,
                   theory_sha256=digest(THEORY.read_bytes()),
                   plans=[digest(plan) for plan in plans],replayed=10,rejected_mutations=4)
    if not args.offline:
        summary.update(search_artifacts=[
            {name:digest((out/str(i)/name).read_bytes())
             for name in ('proof.txt','search.log','candidate.plan')}
            for i in range(1,11)])
        summary.update(prover=digest(PLANNER.read_bytes()),
                       sources={p.name:digest(p.read_bytes()) for p in SHEN})
    (out/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('10 synthetic HOL4 replays, 4 rejected mutations. Historical proof gate unchanged.')


if __name__ == '__main__':
    main()
