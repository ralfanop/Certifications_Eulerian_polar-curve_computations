"""Replay the locally checked Volterra/minor source closure."""
import csv, hashlib, json, sys
from pathlib import Path
import verify_m15_jost522_jacobi as predecessor
core=predecessor.predecessor.core
run=predecessor.predecessor.run
GROUPS={'chambers': 'PermutationChambers', 'symmetric-minor': 'SymmetricMinor', 'minor-series': 'MinorSeries', 'concrete-kernel': 'ConcreteMinor', 'volterra-chains': 'VolterraChains', 'volterra-solution': 'VolterraSolution', 'incoming-amplitude': 'IncomingAmplitude', 'concrete-pais': 'ConcretePais', 'volterra-unique': 'VolterraUnique', 'normalized-boundary': 'VolterraBoundary', 'phase-kernel': 'PaisKernel'}
def load(root):
    src,old=predecessor.load(root)
    new=json.loads((root/"M15_Jost540_PaisTheorems.json").read_text())
    assert not set(new)&set(old)
    assert set(new)<=set(src)
    valid={n for v in new.values() for n in v}
    assert len(valid)==sum(map(len,new.values()))
    edition=json.loads((root/"M15_Jost540_PaisEdition.json").read_text())
    with (root/"M15_Jost540_PaisSemanticDelta.csv").open() as f:
        for row in csv.DictReader(f):
            assert set(row["declarations"].split("; "))<=valid
            assert row["status"] in ("exact","partial","conditional_operator")
            assert row["verified_scope"] and row["remaining_gap"]
            assert row["edition_15tex_sha256"]==edition["15tex_sha256"]
            if row["label"] in edition["labels"]:
                mapping=edition["labels"][row["label"]]
                assert row["number"]==mapping["number"] and int(row["page"])==mapping["page"]
                assert int(row["source_line"])==mapping["source_line"] and row["line_sha256"]==mapping["line_sha256"]
    return src,new
if __name__=="__main__":
    mode,root,group,*args=sys.argv[1:]
    src,ledger=load(Path(root))
    plan,ext=core.closure(src,[core.PREFIX+GROUPS[group]])
    if mode=="imports": print("\n".join(ext))
    elif mode in ("run","audit_compiled"):
        run(src,ledger,plan,Path(args[0]),mode=="audit_compiled")
    else: raise ValueError(mode)
