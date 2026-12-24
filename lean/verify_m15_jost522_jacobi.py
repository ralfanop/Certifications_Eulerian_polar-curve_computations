"""Replay the locally checked absolute-pencil source closure."""
import csv, hashlib, json, sys
from pathlib import Path
import verify_m15_jost522_explicit as predecessor

GROUPS={"cyclic":"TraceCyclic","trace-derivative":"TraceDerivative","absolute-jacobi":"AbsoluteJacobi",
        "conjugated-pencil":"AbsolutePencil","concrete-apex":"ConcreteJacobi","convergence":"AbsoluteConvergence"}
def load(root):
    src,old=predecessor.load(root)
    new=json.loads((root/"M15_Jost522_JacobiTheorems.json").read_text())
    assert not set(new)&set(old)
    assert set(new)<=set(src)
    valid={n for v in new.values() for n in v}
    assert len(valid)==sum(map(len,new.values()))
    with (root/"M15_Jost522_JacobiSemanticDelta.csv").open() as f:
        for row in csv.DictReader(f):
            assert set(row["declarations"].split("; "))<=valid
            assert row["status"] in ("exact","partial","conditional_operator")
            assert row["verified_scope"] and row["remaining_gap"]
    return src,new
if __name__=="__main__":
    mode,root,group,*args=sys.argv[1:]
    src,ledger=load(Path(root))
    plan,ext=predecessor.core.closure(src,[predecessor.core.PREFIX+GROUPS[group]])
    if mode=="imports": print("\n".join(ext))
    elif mode in ("run","audit_compiled"):
        predecessor.run(src,ledger,plan,Path(args[0]),mode=="audit_compiled")
    else: raise ValueError(mode)
