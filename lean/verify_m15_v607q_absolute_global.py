"""Exact-source replay of the absolute mixed logarithmic profiles, exact-center transport and weighted Green operator certificates."""
import csv, hashlib, json, sys
from pathlib import Path
import verify_m15_v607p_absolute_sheet_log as prior
from verify_m15_v607a_monodromy import declarations
replay = prior.replay
STEM = "M15_V607Q_AbsoluteGlobalAudit"
ROOT = STEM

def load(root):
    src, old = prior.load(root)
    ledger = json.loads((root/(STEM+"Theorems.json")).read_text())
    names = {n for v in ledger.values() for n in v}
    assert names and len(names) == sum(map(len, ledger.values()))
    assert not set(ledger) & set(old)
    assert all(declarations(src[m]) == ns for m, ns in ledger.items())
    edition = json.loads((root/(STEM+"Edition.json")).read_text())
    previous = json.loads((root/(prior.STEM+"Edition.json")).read_text())
    assert edition["previous_15tex_sha256"] == previous["15tex_sha256"]
    assert edition["pages"] == 641
    assert edition["lean"] == previous["lean"] and edition["mathlib"] == previous["mathlib"]
    # All five previously certified anchor statements are byte-identical in v641.
    assert edition["labels"] == previous["labels"]
    with (root/(STEM+"SemanticDelta.csv")).open() as f:
        rows = list(csv.DictReader(f))
    assert rows and len(rows) == len({r["label"] for r in rows})
    assert {r["label"] for r in rows} <= set(edition["labels"])
    for r in rows:
        assert set(r["declarations"].split("; ")) <= names
        assert r["status"] == "partial"
        assert r["edition_15tex_sha256"] == edition["15tex_sha256"]
        for k, v in edition["labels"][r["label"]].items():
            assert r[k] == str(v), (r["label"], k)
        assert r["verified_scope"] and r["remaining_gap"]
    plan, _ = replay.core.closure(src, [ROOT])
    assert set(ledger) <= set(plan)
    assert all(not declarations(src[m]) for m in set(plan) - set(ledger)
               if m.startswith("M15_V607Q_"))
    pins = json.loads((root/(STEM+"Dependencies.json")).read_text())
    assert set(pins) == set(plan) - set(ledger)
    for m, digest in pins.items():
        assert hashlib.sha256(src[m].encode()).hexdigest() == digest, m
    return src, ledger

if __name__ == "__main__":
    mode, directory, *args = sys.argv[1:]
    src, ledger = load(Path(directory))
    plan, ext = replay.core.closure(src, [ROOT])
    if mode == "imports":
        print("\n".join(ext))
    elif mode in ("run", "audit_compiled"):
        replay.run(src, ledger, plan, Path(args[0]), mode == "audit_compiled")
    else:
        raise ValueError(mode)
