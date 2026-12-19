"""Portable local preflight. The integrator uses its own trusted copy."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def run(root, mode):
    manifest = json.loads((root/'package.json').read_text())
    for path, expected in manifest['inputs'].items():
        if sha((root/path).read_bytes()) != expected:
            raise ValueError('modified input '+path)
    if mode not in ('check','replay'):
        raise ValueError('expected check or replay')
    solve = mode == 'replay'
    if solve and manifest['stage'] != 'solve':
        raise ValueError('proof discharge blocked pending G1')
    if not manifest['theory']:
        print('Source binding checked. Translation required. No HOL4 claim.')
        return
    hol = Path(os.environ['HOL4_ROOT']).resolve()/'bin/Holmake'
    with tempfile.TemporaryDirectory(prefix='buri-package-') as temp:
        work = Path(temp)
        for path in manifest['inputs']:
            if path.startswith('theory/'):
                shutil.copyfile(root/path,work/Path(path).name)
        target = manifest['theory']
        ids = list(manifest['terms'])
        if solve:
            script = work/(target+'Script.sml')
            source = script.read_text()
            marker = 'val _ = buriTerm.emit '
            if source.count(marker)!=1:
                raise ValueError('missing or ambiguous goal emission')
            # Wrap only the trusted target's own elaborated terms. No external
            # proposition or returned tactic text is inserted into ML.
            bridge = """fun package_emit prefix goals =
  (buriTerm.emit prefix goals;
   buriProofReplay.replay (map (fn (id,t) => (prefix ^ id,t)) goals))
val _ = package_emit """
            script.write_text(source.replace(marker,bridge))
            (work/'expected.txt').write_text(''.join(i+'\n' for i in ids))
            shutil.copyfile(root/'return/proof.plan',work/'proof.plan')
        subprocess.run([hol,'-j1',target+'Theory.uo'],cwd=work,check=True,timeout=180)
        if target != 'buriPackageDemo':
            rows = (work/(target+'.terms')).read_bytes().splitlines()
            terms = {k.decode():sha(v) for k,v in (line.split(b'\t',1) for line in rows)}
            if len(terms)!=len(rows) or any(terms.get(k)!=v for k,v in manifest['terms'].items()):
                raise ValueError('changed or missing HOL4 goal')
        print('HOL4 replay completed' if solve else 'Statement fingerprints checked. Proof UNKNOWN.')


if __name__=='__main__':
    try:
        run(Path(__file__).resolve().parent,sys.argv[1])
    except (IndexError,KeyError,ValueError,OSError,subprocess.SubprocessError) as err:
        sys.exit(str(err))
