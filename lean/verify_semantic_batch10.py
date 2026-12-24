"""Reproduce byte-identical independent Lean modules from the human-readable source.
Audit kernel reports and ledger bindings, not natural-language semantic equivalence."""
from pathlib import Path
import csv, hashlib, re, sys

def sha(b): return hashlib.sha256(b).hexdigest()
def load(root):
    p = root / "Batch10Proofs.lean"
    src = p.read_bytes()
    lines = src.splitlines(keepends=True)
    header = b""
    modules = {}
    group = None
    body = b""
    for line in lines:
        b = re.fullmatch(rb"-- BEGIN (G[0-9]{3})\n", line)
        e = re.fullmatch(rb"-- END (G[0-9]{3})\n", line)
        if b:
            assert group is None
            group = b[1].decode()
            assert group not in modules
            body = b""
        elif e:
            assert group == e[1].decode()
            modules[group] = header + body
            group = None
        elif group:
            body += line
        else:
            assert not modules, "Unmarked text after first group"
            header += line
    assert group is None
    ledger = list(csv.DictReader((root / "M15_semantic_delta_batch10.csv").open(encoding="utf-8-sig")))
    assert len(ledger) == len(modules) == 160
    assert len({r["label"] for r in ledger}) == 160
    rows = {r["batch10_group"]: r for r in ledger}
    assert set(rows) == set(modules)
    for g, mod in modules.items():
        r = rows[g]
        assert sha(mod) == r["batch10_source_sha256"], g
        assert r["batch10_declarations"] == f"M15.Semantic504Batch10.{g}.checked"
        assert r["batch10_status"] in {"exact","exact_conditional_model","partial"}
        assert r["batch10_verified_scope"] and r["batch10_remaining_gap"]
        assert r["edition_15tex_sha256"] == "ff09cccecfab03aca38193393a0807b458a5ef61658cddaf8f1b5e6cc083cf9d"
        for k in ("source_SHA256", "source_file_sha256"):
            assert re.fullmatch(r"[0-9a-f]{64}", r[k])
        assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b",mod),g
        print_names = re.findall(rb"^#print axioms (\S+)",mod,re.M)
        assert print_names == [r["batch10_declarations"].encode()],g
        assert not re.search(rb"M15\.Semantic504Batch10\.G(?!"+g[1:].encode()+rb"\b)",mod),g
    return modules, rows

def audit(logs, names):
    allowed = {"propext","Classical.choice","Quot.sound"}
    reports = {}
    for p in logs:
        txt = p.read_text()
        assert not re.search(r"error:|sorryAx|Lean\.ofReduceBool|declaration uses .sorry.",txt),p
        for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",txt,re.S):
            assert name not in reports,name
            reports[name] = set(re.findall(r"[\w.]+",axioms))
        for name in re.findall(r"'([^']+)' does not depend on any axioms",txt):
            assert name not in reports,name
            reports[name] = set()
    assert set(reports) == set(names), (set(names)-set(reports),set(reports)-set(names))
    for name, axs in reports.items():
        assert axs <= allowed, (name,axs)
    print(f"{len(reports)} checked declarations; all kernel reports within standard axiom allowlist; no sorryAx.")
    return reports

if __name__ == "__main__":
    mode, root, *args = sys.argv[1:]
    modules, rows = load(Path(root))
    if mode == "extract":
        g, target = args
        Path(target).write_bytes(modules[g])
        print(f"{g} / M15 equation {rows[g]['number']} / {rows[g]['label']}: {sha(modules[g])}")
    elif mode == "audit":
        g, log = args
        audit([Path(log)], [rows[g]["batch10_declarations"]])
        print(f"Semantic ledger scope: {rows[g]['batch10_verified_scope']}")
        print(f"Remaining gap: {rows[g]['batch10_remaining_gap']}")
    elif mode == "local":
        audit(map(Path,args), [r["batch10_declarations"] for r in rows.values()])
    else: raise ValueError(mode)
