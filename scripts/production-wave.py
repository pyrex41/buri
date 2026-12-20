"""Schedule scoped model work and assemble reviewed HOL4 sources for fresh replay."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/'migration'
PROOFS = ROOT/'hol4/production'


def wave():
    raw = (DATA/'entry-v021.json').read_bytes()
    model = json.loads(raw)
    review = json.loads((DATA/'entry-v021-reviews.json').read_bytes())
    terms = model['release_goals']
    if (review['manifest_sha256'] != hashlib.sha256(raw).hexdigest()
            or review['revision'] != model['revision'] or review['reviews'].keys() != terms.keys()):
        raise ValueError('review scope changed')
    jobs = {}
    for key, digest in terms.items():
        note = review['reviews'][key]
        if note['term_sha256'] != digest or not note['scope'] or not note['source']:
            raise ValueError('review drift '+key)
        jobs[key] = 'eligible' if note['verdict'] == 'model_consistent' else 'hold'
    # The original implementation issue remains open even when the
    # independently reviewed projection is proved exactly as written.
    detail = json.loads((DATA/'inline-model-review.json').read_bytes())
    key = 'Entry021.inline_alloc_failure'
    if (detail['id'] != key or detail['term_sha256'] != terms[key]
            or detail['revision'] != model['revision']
            or detail['manifest_sha256'] != review['manifest_sha256']
            or detail['models'] != {m: model['models'][m] for m in
                                    ('buriJitEntryObligations','buriJitInline021')}
            or review['reviews'][key]['verdict'] != 'issue'
            or detail['implementation_gate'] != 'blocked'
            or detail['model_gate'] != 'eligible_for_scoped_model_discharge'
            or detail['model_verdict'] != 'model_consistent'):
        raise ValueError('invalid inline scope review')
    jobs[key] = 'eligible'
    scripts = json.loads((DATA/'production-wave.json').read_text())
    seen = set()
    for file, names in scripts.items():
        if file not in {p.name for p in PROOFS.glob('*.sml')} or file in ('Replay.sml','Arithmetic.sml'):
            raise ValueError('unknown proof file '+file)
        for name in names:
            key = 'Entry021.' + name
            if jobs.get(key) != 'eligible' or key in seen:
                raise ValueError('ineligible or duplicate target '+key)
            seen.add(key)
            jobs[key] = 'replay'
    return jobs, scripts


def prepare(work):
    jobs, scripts = wave()
    original = work/'buriJitEntryObligationsScript.sml'
    text = original.read_text()
    # Preserve the pinned goal file. Serialize the actual theorem conclusions
    # separately with the same HOL4 serializer and compare both to the pins.
    end = 'val _ = export_theory();'
    if text.count(end) != 1 or not text.rstrip().endswith(end):
        raise ValueError('unexpected obligation theory')
    parts = ['val _ = OS.FileSys.rename {old="buriJitEntryObligations.terms",new="registered.terms"};',
             (PROOFS/'Replay.sml').read_text()]
    for file in scripts:
        parts.append('local')
        if file == 'functions.sml':
            parts.append((PROOFS/'Arithmetic.sml').read_text())
        parts.extend([(PROOFS/file).read_text(), 'in val _ = () end;'])
    parts.extend(['val _ = writeChecked ();', end])
    original.write_text(text.replace(end, '\n'.join(parts)))
    return {k for k,v in jobs.items() if v == 'replay'}


if __name__ == '__main__':
    print(json.dumps(wave()[0], indent=2))
