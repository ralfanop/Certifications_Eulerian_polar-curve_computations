"""Audit the certified declarations from an independent downstream Lean import.

No theorem is proved here. The manifest pins the audited source blob and
number of audit entries. A generated client imports one library, checks
each exported name, and prints its transitive axiom dependencies.
"""
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent
MANIFEST = json.loads((ROOT / "interface_contract_manifest.json").read_text())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PATTERN = r"^#print axioms ([\w.]+)\s*$"


def expected(module):
    assert module in MANIFEST["modules"], module
    entry = MANIFEST["modules"][module]
    source = ROOT / (module + ".lean")
    blob = subprocess.check_output(
        ["git", "hash-object", str(source)], text=True, cwd=ROOT
    ).strip()
    assert blob == entry["blob"], (module, "source blob changed", blob, entry["blob"])
    names = re.findall(PATTERN, source.read_text(), re.M)
    assert len(names) == entry["audit_entries"], (module, names)
    assert len(set(names)) == len(names), (module, "duplicate audit entries")
    return names


def prepare(module, dest):
    names = expected(module)
    lines = [f"import {module}", "", "set_option pp.universes true", ""]
    for name in names:
        lines.extend([f"#check {name}", f"#print axioms {name}"])
    pathlib.Path(dest).write_text("\n".join(lines) + "\n")


def verify(module, log_file):
    names = expected(module)
    log = pathlib.Path(log_file).read_text()
    observed = {}
    for match in re.finditer(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log
    ):
        name = match.group(1)
        assert name not in observed, (module, "duplicate audit output", name)
        observed[name] = {
            a.strip() for a in (match.group(2) or "").split(",") if a.strip()
        }
    assert set(names) == set(observed), (module, set(names) - set(observed), set(observed) - set(names))
    for name, axioms in observed.items():
        assert axioms <= ALLOWED, (module, name, axioms - ALLOWED)
    assert "sorryAx" not in log
    print(f"PASS: {module}: {len(names)} downstream exports; source identity and standard axioms verified")


if __name__ == "__main__":
    mode, module, path = sys.argv[1:]
    if mode == "prepare":
        prepare(module, path)
    elif mode == "verify":
        verify(module, path)
    else:
        raise ValueError(mode)
