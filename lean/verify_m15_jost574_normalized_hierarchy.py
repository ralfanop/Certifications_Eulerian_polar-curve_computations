"""Replay normalized arbitrary-order geometry, complex H² Hamiltonians and physical-frequency scattering."""
import csv, hashlib, json, sys
from pathlib import Path
import verify_m15_jost540_complex_completion as predecessor
core=predecessor.core
run=predecessor.run
STEM='M15_Jost574_NormalizedHierarchy'
def load(root):
    src,old=predecessor.load(root)
    src.update({p.stem:p.read_text() for p in root.glob('M15_Jost540_*.lean')})
    src.update({p.stem:p.read_text() for p in root.glob('M15_Jost574_*.lean')})
    ledger=json.loads((root/(STEM+'Theorems.json')).read_text())
    assert not set(ledger)&set(old)
    assert set(ledger)<=set(src)
    names={n for ns in ledger.values() for n in ns}
    assert len(names)==sum(map(len,ledger.values()))
    edition=json.loads((root/(STEM+'Edition.json')).read_text())
    with (root/(STEM+'SemanticDelta.csv')).open() as f:
        for row in csv.DictReader(f):
            assert set(row['declarations'].split('; '))<=names
            assert row['status'] in ('exact_extension','partial')
            assert row['edition_15tex_sha256']==edition['15tex_sha256']
            m=edition['labels'][row['label']]
            assert row['number']==m['number'] and int(row['page'])==m['page']
            assert int(row['source_line'])==m['source_line'] and row['line_sha256']==m['line_sha256']
            assert row['statement_sha256']==m['statement_sha256']
            assert row['verified_scope'] and row['remaining_gap']
    with (root/(STEM+'Relocation.csv')).open() as f:
        moved=list(csv.DictReader(f))
    assert len(moved)==31 and len({row['label'] for row in moved})==17
    for row in moved:
        assert row['current_15tex_sha256']==edition['15tex_sha256']
        assert row['prior_verified_scope'] and row['prior_remaining_gap']
    return src,ledger
if __name__=='__main__':
    mode,root,*args=sys.argv[1:]
    src,ledger=load(Path(root))
    plan,ext=core.closure(src,[STEM+'Audit'])
    if mode=='imports': print('\n'.join(ext))
    elif mode in ('run','audit_compiled'): run(src,ledger,plan,Path(args[0]),mode=='audit_compiled')
    else: raise ValueError(mode)
