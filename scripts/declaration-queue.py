"""Join Rocq glob spans to lexical and typed HOL labels. Never infer parity."""
import collections
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'migration'


def rows():
    sources = runpy.run_path(str(ROOT/'scripts/source-declarations.py'))['inventory']()['files']
    paths = {f['path']:f['sha256'] for f in sources}
    terms = json.loads((DATA/'terms.json').read_text())
    proof_defs = json.loads((DATA/'proof-definitions.json').read_text())
    supplement = runpy.run_path(str(ROOT/'scripts/combined-schemes.py'))['supplemented']
    candidates = collections.defaultdict(dict)
    extra = {'arm819':'arm-819.jsonl', 'islaris819':'islaris-819.jsonl', 'lps930':'lps-930.jsonl',
             'spike819':'spike-819.jsonl', 'probe819':'probe-819.jsonl', 'image818':'image-818.jsonl'}
    for lane in ('core','jit','audits','harness','recovery',*extra):
        snapshot = DATA/extra.get(lane, lane+'-818.jsonl')
        with snapshot.open() as stream:
            for entry in map(json.loads,stream):
                path = entry['path']
                if paths.get(path) != entry['source']:
                    raise ValueError('source mismatch '+path)
                if 'object' in entry:
                    if lane in candidates[path]:
                        raise ValueError('duplicate module '+path)
                    candidates[path][lane] = entry
    mapped = collections.Counter()
    for f in sources:
        path = f['path']
        raw = (ROOT/path).read_bytes()
        lex = f['declarations']
        lanes = candidates[path]
        variants = {(e['module'],tuple(e['declarations'])) for e in lanes.values()}
        header = dict(path=path,source=f['sha256'],proof='UNKNOWN',semantic_review='pending')
        if len(variants) != 1:
            yield dict(header,action='reconcile' if variants else 'capture_object')
            continue
        module,records = variants.pop()
        observed = {k:e['glob'] for k,e in lanes.items()}
        if not records:
            yield dict(header,action='map_audit' if path.startswith('rocq/Audit') else 'inspect_empty',glob=observed)
        spans = {row['byte_start']:row for row in lex}
        from bisect import bisect_right
        starts = sorted(spans)
        for record, synthetic in supplement(module.removeprefix('Buri.'), records, raw, proof_defs):
            kind,span,scope,name = record.split(maxsplit=3)
            lo,hi = map(int,span.split(':'))
            if not 0 <= lo <= hi < len(raw):
                raise ValueError((path,record))
            i = bisect_right(starts,lo)-1
            cmd = spans[starts[i]] if i >= 0 else None
            if cmd and hi >= cmd['byte_end_exclusive']:
                cmd = None
            qualified = '.'.join([module]+([] if scope=='<>' else [scope])+[name])
            key = qualified.removeprefix('Buri.')
            action = 'map_definition_or_context'
            if kind=='prf' or (kind=='def' and ((cmd and cmd['kind']=='Example') or proof_defs.get(key,{}).get('source')==path)):
                action = 'translate_goal'
                if key in terms:
                    mapped[key]+=1
                    action = 'review_statement'
            if lanes.keys() & (extra.keys() - {'arm819'}):
                header['capture'] = {k: {field:obj[field] for field in ('module','object','queries')}
                                     for k,obj in lanes.items()}
            yield dict(header,action=action,qualified=qualified,kind=kind,
                       span=span,lexical_kind='Combined Scheme' if synthetic else cmd['kind'] if cmd else None,
                       provenance='source' if synthetic else 'glob',
                       name_matches_bytes=raw[lo:hi+1]==name.encode(),
                       glob=observed,goal=terms.get(key) if action=='review_statement' else None)
    if set(terms) != set(mapped) or any(n!=1 for n in mapped.values()):
        raise ValueError('orphan or ambiguous HOL labels: '+str(
            [k for k in terms if mapped[k]!=1]))


if __name__ == '__main__':
    result = list(rows())
    if sys.argv[1:] == ['--summary']:
        print(json.dumps(collections.Counter(r['action'] for r in result),sort_keys=True))
    elif sys.argv[1:]:
        sys.exit('usage: declaration-queue.py [--summary]')
    else:
        for r in result:
            print(json.dumps(r,sort_keys=True))
