"""Verify optional sibling source pins without loading any proof code."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def check(repo):
    catalog = json.loads((ROOT/'migration/meta-resources.json').read_text())
    campaign = json.loads((ROOT/'migration/campaign.json').read_text())
    tasks = {t['id'] for t in campaign['tasks']}
    terms = {'Buri.'+k for k in json.loads((ROOT/'migration/terms.json').read_text())}
    for ref in catalog:
        if not ref['tasks'] or not set(ref['tasks']) <= tasks or not set(ref['goals']) <= terms:
            raise ValueError('unknown resource target')
        data = subprocess.check_output(['git','-C',str(repo),'cat-file','blob',
                                        ref['commit']+':'+ref['path']], timeout=20)
        if hashlib.sha256(data).hexdigest()!=ref['sha256'] or ref['anchor'].encode() not in data:
            raise ValueError('resource drift '+ref['path'])
    print(len(catalog),'meta-spec source references verified. Proof status unchanged.')


if __name__=='__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT.parent/'meta-spec')
