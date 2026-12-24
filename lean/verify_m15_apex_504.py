"""Check the 504-page M15 label map against a fresh Lean 4.19 audit.
The TeX review is separate. With a private 15.tex, pass its path after the log.
"""
import csv
import hashlib
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
edition = "ff09cccecfab03aca38193393a0807b458a5ef61658cddaf8f1b5e6cc083cf9d"
module = root / "M15_Apex_7_4a.lean"
numeric = root / "M15_7_4a_FLINT_Arb_3600000bit.zip"


def check(ok, message):
    if not ok:
        raise SystemExit(f"Failed: {message}")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(log, tex=None):
    code = module.read_text(encoding="utf-8")
    check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx)\b", code), "proof bypass")
    decl, thms = {}, set()
    for i, line in enumerate(code.splitlines(), 1):
        if line.startswith("namespace "):
            ns = line.split()[1]
        m = re.match(r"(?:@\[simp\] )?(theorem|def|abbrev) (\w+)", line)
        if m:
            name = ns + "." + m[2]
            decl[name] = i
            if m[1] == "theorem":
                thms.add(name)
    observed = set()
    for line in log.read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
        if m:
            check(m[1] not in observed, "duplicate report")
            observed.add(m[1])
            if m[2]:
                check(set(m[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, m[1])
    check(observed == thms and len(thms) == 66, "incomplete axiom audit")
    if tex:
        check(digest(tex) == edition, "edition")
        lines = tex.read_text(encoding="utf-8").splitlines(keepends=True)
    with (root / "M15_semantic_delta_apex_504.csv").open(encoding="utf-8-sig") as f:
        rows = list(csv.DictReader(f))
    targets = set("24 25 26 27 30 433 7.4a 446a 446b 446c 446d 446e 446f 446g 1a".split())
    check({r["number"].split()[-1] for r in rows} == targets, "scope")
    check(len({r["label"] for r in rows}) == len(rows) == 15, "labels")
    source_hash, numeric_hash = digest(module), digest(numeric)
    for r in rows:
        n = r["number"].split()[-1]
        ids = r["apex_declarations"].split("; ")
        check(r["apex_lean_sha256"] == source_hash and r["edition_15tex_sha256"] == edition, n)
        check([decl[k] for k in ids] == list(map(int, r["apex_lean_lines"].split("; "))), n)
        check(set(ids) & thms and r["apex_verified_scope"] and r["apex_limit"], n)
        if n == "7.4a":
            check(r["label"] == "prop:eulerian-apex-hull" and r["apex_status"] == "exact", n)
            check({"M15.Apex.proposition_7_4a", "M15.Apex.Text.semantic_7_4a"} <= set(ids), n)
        if n in {"30", "7.4a", "446b", "446g"}:
            check(r["arb_zip_sha256"] == numeric_hash and r["arb_target"], n)
            check((r["arb_working_bits"], r["arb_decimal_places"]) == ("3600000", "1000001"), n)
        else:
            check(not r["arb_target"] and not r["arb_zip_sha256"], n)
        if tex:
            check(r"\label{" + r["label"] + "}" in lines[int(r["label_line"])-1], n)
            text = "".join(lines[int(r["source_line"])-1:])
            env = re.match(r"\\begin\{(\w+)\}", text)[1]
            end = r"\end{" + env + "}"
            raw = text[:text.index(end)+len(end)]
            check(hashlib.sha256(raw.encode()).hexdigest() == r["source_SHA256"], n)
    print("OK | 66 theorem reports | 15 mapped labels | 4 numerical references")


if __name__ == "__main__":
    verify(*map(Path, sys.argv[1:]))
