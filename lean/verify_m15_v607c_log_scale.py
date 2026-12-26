"""Exact source and kernel dependency audit of the Jost logarithmic scale."""
import csv, hashlib, json, re, sys
from pathlib import Path
import verify_m15_v607b_half_monodromy as prior
replay=prior.replay
STEM="M15_V607C_LogScaleAudit"
ROOT="M15_V607C_OperatorLogObstruction"
def load(root):
    src,old=prior.load(root)
    ledger=json.loads((root/(STEM+"Theorems.json")).read_text())
    names={n for v in ledger.values() for n in v}
    assert len(names)==sum(map(len,ledger.values()))==75
    assert not set(ledger)&set(old)
    for m,ns in ledger.items(): assert ns==prior.prior.declarations(src[m]),m
    edition=json.loads((root/(STEM+"Edition.json")).read_text())
    assert edition==json.loads((root/(prior.STEM+"Edition.json")).read_text())
    with (root/(STEM+"SemanticDelta.csv")).open() as f: rows=list(csv.DictReader(f))
    assert len(rows)==len({r["label"] for r in rows})==5
    assert set(edition["labels"])=={r["label"] for r in rows}
    for r in rows:
        assert set(r["declarations"].split("; ")) <= names
        assert r["status"]=="partial"
        assert r["edition_15tex_sha256"]==edition["15tex_sha256"]
        for k,v in edition["labels"][r["label"]].items(): assert r[k]==str(v),(r["label"],k)
        assert r["verified_scope"] and r["remaining_gap"]
    plan,_=replay.core.closure(src,[ROOT])
    pins=json.loads((root/(STEM+"Dependencies.json")).read_text())
    assert set(pins)==set(plan)-set(ledger)
    for m,h in pins.items(): assert hashlib.sha256(src[m].encode()).hexdigest()==h,m
    return src,ledger
if __name__=="__main__":
    mode,root,*args=sys.argv[1:]
    src,ledger=load(Path(root))
    plan,ext=replay.core.closure(src,[ROOT])
    if mode=="imports": print("\n".join(ext))
    elif mode in ("run","audit_compiled"): replay.run(src,ledger,plan,Path(args[0]),mode=="audit_compiled")
    else: raise ValueError(mode)
