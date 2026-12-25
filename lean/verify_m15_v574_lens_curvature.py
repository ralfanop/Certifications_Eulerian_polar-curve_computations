"""Replay the radial lens, broken-stick and harmonic-curvature certifications."""
import csv, json, re, sys
from pathlib import Path
import verify_m15_jost522_explicit as replay

STEM = 'M15_V574_LensCurvature'
def load(root):
    src = {p.stem:p.read_text() for p in root.glob('M15_V574_*.lean')}
    ledger = json.loads((root/(STEM+'Theorems.json')).read_text())
    names = {n for ns in ledger.values() for n in ns}
    assert len(names) == sum(map(len, ledger.values())) == 141
    assert set(src) == set(ledger) | {STEM+'Audit'}
    for m, ns in ledger.items():
        namespace = re.search(r'^namespace (\S+)',src[m],re.M)[1]
        assert ns == [namespace+'.'+n for n in re.findall(r'^theorem (\w+)',src[m],re.M)]
    edition = json.loads((root/(STEM+'Edition.json')).read_text())
    with (root/(STEM+'SemanticDelta.csv')).open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==12 and len({r['label'] for r in rows})==12
    for r in rows:
        assert set(r['declarations'].split('; ')) <= names
        assert r['status'] in ('exact_radial','exact_scalar','partial')
        assert r['edition_15tex_sha256']==edition['15tex_sha256']
        m=edition['labels'][r['label']]
        for k,v in m.items(): assert r[k]==str(v),(r['label'],k)
        assert r['verified_scope'] and r['remaining_gap']
    with (root/(STEM+'Relocation.csv')).open() as f:
        moved=list(csv.DictReader(f))
    assert len(moved)==46 and len({r['label'] for r in moved})==27
    for r in moved:
        assert r['current_statement_sha256']==r['previous_statement_sha256']
        assert r['current_15tex_sha256']==edition['15tex_sha256']
        assert r['prior_verified_scope'] and r['prior_remaining_gap']
    return src,ledger
if __name__=='__main__':
    mode,root,*args=sys.argv[1:]
    src,ledger=load(Path(root))
    plan,ext=replay.core.closure(src,[STEM+'Audit'])
    if mode=='imports': print('\n'.join(ext))
    elif mode in ('run','audit_compiled'): replay.run(src,ledger,plan,Path(args[0]),mode=='audit_compiled')
    else: raise ValueError(mode)
