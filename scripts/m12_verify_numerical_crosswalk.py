"""Check the full numeric inventory against authenticated archive payloads
and the new eight-scalar certificate, after their numerical audits."""
import gzip,json,sys,zipfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
D=json.loads((ROOT/"docs/manuscript12/M12_NUMERICAL_CROSSWALK.json").read_text())
T=json.loads((ROOT/"scripts/m12_seven_ci/targets.json").read_text())
assert D["source"]=="12.tex"
assert D["source_archive"]=="Manuscript_12_20261207_CONDITIONAL_THEOREM516_COMPLETE.zip"
assert D["source_sha256"]=="e129cd3e498cb6412b9d6fa73319e6ccdb9e7025fb8ee38724afc9b9126f0099"
assert D["pdf_sha256"]=="d8239f3d53d9ac80ff72e843ef244ac3e4886b0e8c49351dc6c2265ff690d3c2"
assert not D["uncovered"]
folder=Path(sys.argv[1])
def member(z,name):
    matches=[p for p in z.namelist() if p.rsplit("/",1)[-1]==name]
    assert len(matches)==1
    return z.read(matches[0])
expected=set()
for e in D["entries"]:
    match=[t for t in T["arb"] if t[2]==e["artifact"]]
    assert len(match)==1
    rid,head,aid,digest,producer=match[0]
    assert (rid,head,digest,producer)==(e["run"],e["head"],e["artifact_sha256"],e["producer"])
    assert e["label"] and e["line"]>0 and e["formula"]
    expected.add((aid,e["record"]))
assert len(expected)==len(D["entries"])==48
actual=set()
for aid,name in [(14508409529,"m12-fixed-decimal-endpoints.jsonl.gz"),(15097309262,"m12-quartic-fixed-endpoints.jsonl.gz"),(15139623036,"m12-krein-fixed-endpoints.jsonl.gz")]:
    with zipfile.ZipFile(folder/(str(aid)+".zip")) as z:
        actual.update((aid,json.loads(l)["name"]) for l in gzip.decompress(member(z,name)).splitlines())
with zipfile.ZipFile(folder/"15125570230.zip") as z:
    actual.update((15125570230,r["name"]) for r in json.loads(member(z,"m12-table-70000.json"))["checks"])
with zipfile.ZipFile(folder/"15276339991.zip") as z:
    actual.update((15276339991,k) for k in json.loads(member(z,"manifest.json"))["records"])
assert actual==expected
with gzip.open(folder/"m12-eight-scalar-endpoints.jsonl.gz","rt") as f:
    fresh={r["name"]:r for r in map(json.loads,f)}
assert len(fresh)==len(D["new_entries"])==8
for e in D["new_entries"]:
    r=fresh.pop(e["record"])
    assert (r["printed"],r["printed_mode"])==(e["printed"],e["printed_mode"])
    p=e["precision"]
    assert (r["working_bits"],r["fixed_decimal_places"],r["significant_digits"])==(p["working_bits"],p["fractional_places"],p["significant_digits"])
    assert e["label"] and e["line"]>0 and e["formula"]
assert not fresh
print("NUMERICAL CROSSWALK PASS: 48 authenticated archived records and 8 newly certified printed scalar placements",flush=True)
