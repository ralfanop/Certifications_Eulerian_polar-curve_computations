"""Replay trace identities against the pinned predecessor source closure."""
import csv,json,sys
from pathlib import Path
import verify_m15_jost540_pais as predecessor
core=predecessor.core
run=predecessor.run
GROUPS={'hs-adjoint':'HSAdjointTrace','hs-kernel':'HSTraceKernel','green-trace':'GreenTrace','weighted-trace':'WeightedGreenTrace','concrete-first-trace':'ConcreteFirstTrace'}
def load(root):
    src,old=predecessor.load(root)
    ledger=json.loads((root/'M15_Jost540_GreenTraceTheorems.json').read_text())
    assert not set(ledger)&set(old)
    assert set(ledger)<=set(src)
    names={n for nn in ledger.values() for n in nn}
    assert len(names)==sum(map(len,ledger.values()))
    edition=json.loads((root/'M15_Jost540_GreenTraceEdition.json').read_text())
    with (root/'M15_Jost540_GreenTraceSemanticDelta.csv').open() as f:
        for row in csv.DictReader(f):
            assert set(row['declarations'].split('; '))<=names
            assert row['status'] in ('exact','partial','conditional_operator')
            assert row['edition_15tex_sha256']==edition['15tex_sha256']
            m=edition['labels'][row['label']]
            assert row['number']==m['number'] and int(row['page'])==m['page']
            assert int(row['source_line'])==m['source_line'] and row['line_sha256']==m['line_sha256']
            assert row['verified_scope'] and row['remaining_gap']
    return src,ledger
if __name__=='__main__':
    mode,directory,group,*args=sys.argv[1:]
    src,ledger=load(Path(directory))
    plan,ext=core.closure(src,[core.PREFIX+GROUPS[group]])
    if mode=='imports': print('\n'.join(ext))
    elif mode in ('run','audit_compiled'):
        run(src,ledger,plan,Path(args[0]),mode=='audit_compiled')
    else: raise ValueError(mode)
