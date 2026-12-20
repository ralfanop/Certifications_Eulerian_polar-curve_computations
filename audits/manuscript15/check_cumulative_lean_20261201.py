#!/usr/bin/env python3
"""Compile the actual M15 module inventory and record audited declaration evidence.
This does not establish equation-level semantic correspondence."""
import csv
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

root = Path.cwd()
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
build = root / ".lake/build/lib/lean"
build.mkdir(parents=True, exist_ok=True)
rows = list(csv.DictReader((root.parent / "audits/manuscript15/M15_20261130_SECTION11_COMPLETE_equation_audit.csv").open()))
assert [int(r["equation"]) for r in rows] == list(range(1, 759))
assert all(r["semantic_status"] != "verified" or
           all(r[k] for k in ("latex_label", "lean_module", "lean_declaration", "ci_run", "review_note"))
           for r in rows)
assert all(r["page"] for r in rows)
assert all(r["latex_label"].startswith("eq:grav-") for r in rows[645:743])
allowed = {"propext", "Classical.choice", "Quot.sound"}
state = {}
records = []
bad = []
disk_root = root / "EulerianGrothendieck"
disk_modules = {"DiskFamily20261127", "DiskFamilyExtremizers20261127",
                "DiskFamilyCassiniTaylor20261127", "DiskFamilyDifferential20261127"}
disk_prepared = False

def prepare_disk():
    global disk_prepared
    if disk_prepared:
        return
    assert (disk_root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.24.0"
    steps = [
        ["lake", "update"],
        ["lake", "exe", "cache", "get"],
        ["lake", "build", "EulerianGrothendieck.ComplexArcsineDisk", "Bridge.AppendixAGd"],
    ]
    with (out / "disk-environment.log").open("w") as f:
        for command in steps:
            proc = subprocess.run(command, cwd=disk_root, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            f.write(proc.stdout)
            f.flush()
            if proc.returncode or re.search(r"(?m)^error:|declaration uses .sorry.|sorryAx|Lean\.ofReduceBool", proc.stdout):
                raise RuntimeError("disk environment preparation failed: " + str(command))
        revision = subprocess.check_output(
            ["git", "-C", str(disk_root / ".lake/packages/mathlib"), "rev-parse", "HEAD"], text=True).strip()
        assert revision == "f897ebcf72cd16f89ab4577d0c826cd14afaafc7", revision
        f.write("Pinned disk mathlib: " + revision + "\n")
    disk_prepared = True

def compile_module(p):
    p = p.resolve()
    if p in state:
        if state[p] == "visiting":
            raise RuntimeError("import cycle: " + str(p))
        return state[p] == "ok"
    state[p] = "visiting"
    rel = p.relative_to(root)
    name = ".".join(rel.with_suffix("").parts)
    src = p.read_text()
    # Import lines in the source header; only repository-local paths are compiled here.
    deps = []
    for m in re.finditer(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", src, re.M):
        for imp in m.group(1).split("--", 1)[0].split():
            dep = root / (imp.replace(".", "/") + ".lean")
            if dep.is_file() and not imp.startswith("Mathlib."):
                deps.append(dep)
    dep_ok = all([compile_module(d) for d in deps])
    rec = {"module": name, "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
           "imports": [str(d.relative_to(root)) for d in deps], "axiom_audits": {}}
    records.append(rec)
    if not dep_ok:
        rec["status"] = "blocked_by_dependency"
        bad.append(name)
        state[p] = "failed"
        return False
    work = root
    if rel.parent == Path("Manuscript15") and p.stem in disk_modules:
        prepare_disk()
        work = disk_root
        destination = work / rel
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, destination)
        assert destination.read_bytes() == p.read_bytes()
        rec["environment"] = "nested Lean v4.24.0, mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
    else:
        rec["environment"] = "root Lean v4.35.0-rc3"
    target = work / ".lake/build/lib/lean" / rel.with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(["lake", "env", "lean", "-M16768", "-o", str(target), str(rel)],
                          cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = proc.stdout
    (out / (name + ".log")).write_text(log)
    names = re.findall(r"^#print axioms\s+(\S+)\s*$", src, re.M)
    fail = proc.returncode != 0 or bool(re.search(
        r"(?m)^[^\n]*:\d+:\d+: error:|declaration uses .sorry.|sorryAx|Lean\.ofReduceBool", log))
    # Lean prints fully qualified names even when the source command uses
    # a namespace-local spelling. Match exact names first, then unique suffixes;
    # ambiguity or a missing print is a failure, never an exemption.
    reported = {}
    for m in re.finditer(r"(?m)^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log):
        q = m.group(1)
        axioms = [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
        if q in reported and reported[q] != axioms:
            fail = True
        reported[q] = axioms
        fail |= not set(axioms) <= allowed
    for n in dict.fromkeys(names):
        query = n.removeprefix("_root_.")
        matches = [query] if query in reported else [q for q in reported if q.endswith("." + query)]
        if len(matches) != 1:
            rec["axiom_audits"][n] = None
            fail = True
        else:
            qualified = matches[0]
            rec["axiom_audits"][qualified] = reported[qualified]
            fail |= not set(reported[qualified]) <= allowed
    # Explicitly distinguish printed audits from all environment declarations.
    rec["printed_audit_count"] = len(set(names))
    rec["status"] = "failed" if fail else "ok"
    state[p] = rec["status"]
    if fail:
        bad.append(name)
    print(name, rec["status"], "printed audits:", len(set(names)), flush=True)
    (out / "manifest.json").write_text(json.dumps(records, indent=2))
    return not fail

for path in sorted((root / "Manuscript15").rglob("*.lean")):
    compile_module(path)
summary = {"module_count_including_local_dependencies": len(records),
           "failed_or_blocked": bad,
           "printed_audits": sum(r.get("printed_audit_count", 0) for r in records),
           "equation_rows": len(rows),
           "semantic_verified_rows": sum(r["semantic_status"] == "verified" for r in rows),
           "scope": "kernel compilation and explicit axiom audit; not proof of full equation coverage"}
(out / "summary.json").write_text(json.dumps(summary, indent=2))
print(json.dumps(summary), flush=True)
sys.exit(bool(bad))
