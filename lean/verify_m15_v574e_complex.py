"""Exact-source Lean replay and semantic delta for M15 (574 pages)."""
import csv,hashlib,json,re,sys
from pathlib import Path
import verify_m15_jost522_explicit as replay
STEM='M15_V574E_ComplexAudit'
def declarations(src):
    ns=[]; out=[]
    for line in src.splitlines():
        if m:=re.match(r'^namespace (\S+)$',line): ns.append(m[1])
        elif m:=re.match(r'^end (\S+)$',line):
            if ns and ns[-1]==m[1]: ns.pop()
        elif m:=re.match(r'^theorem (\w+)',line): out.append('.'.join(ns+[m[1]]))
    return out
def load(root):
    # The preceding signed-frequency, parametric Jost, normalized Eulerian and nuclear trace sources are actual dependencies.
    src,_=replay.core.load(root)
    src.update({p.stem:p.read_text() for p in root.glob('M15_*.lean')})
    ledger=json.loads((root/(STEM+'Theorems.json')).read_text())
    names={n for v in ledger.values() for n in v}
    assert len(names)==sum(map(len,ledger.values()))==197
    assert set(ledger)|{STEM}=={p.stem for p in root.glob('M15_V574E_*.lean')}
    for m,ns in ledger.items(): assert ns==declarations(src[m]),m
    edition=json.loads((root/(STEM+'Edition.json')).read_text())
    with (root/(STEM+'SemanticDelta.csv')).open() as f: rows=list(csv.DictReader(f))
    assert len(rows)==len({r['label'] for r in rows})==6
    assert set(edition['labels'])=={r['label'] for r in rows}
    for r in rows:
        assert set(r['declarations'].split('; ')) <= names
        assert r['status'] in ('exact_geometric','exact_analytic','exact_coordinate','exact_operator','partial')
        assert r['edition_15tex_sha256']==edition['15tex_sha256']
        for k,v in edition['labels'][r['label']].items(): assert r[k]==str(v),(r['label'],k)
        assert r['verified_scope'] and r['remaining_gap']
    plan,_=replay.core.closure(src,[STEM])
    pins=json.loads((root/(STEM+'Dependencies.json')).read_text())
    assert set(pins)=={m for m in plan if not m.startswith('M15_V574E_')}
    for m,h in pins.items(): assert hashlib.sha256(src[m].encode()).hexdigest()==h,m
    return src,ledger
if __name__=='__main__':
    mode,root,*args=sys.argv[1:]
    src,ledger=load(Path(root))
    plan,ext=replay.core.closure(src,[STEM])
    if mode=='imports': print('\n'.join(ext))
    elif mode in ('run','audit_compiled'): replay.run(src,ledger,plan,Path(args[0]),mode=='audit_compiled')
    else: raise ValueError(mode)
