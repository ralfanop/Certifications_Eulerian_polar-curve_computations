#!/usr/bin/env python3
"""Recompile every SpecialImaginaryPoint source and its local import closure
at a single immutable main snapshot. Audit actual imported theorem constants,
not just the manually enumerated #print axioms commands. Separate Lean
processes prevent unrelated legacy modules from colliding. The audit does
not claim that a compiled proposition is equivalent to a printed result."""
import argparse, hashlib, json, os, pathlib, re, subprocess, sys
P = pathlib.Path
ap = argparse.ArgumentParser()
ap.add_argument("--snapshot", required=True)
ap.add_argument("--shard", type=int, required=True)
ap.add_argument("--shards", type=int, default=8)
ap.add_argument("--out", required=True)
a = ap.parse_args()
root = P.cwd()
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==a.snapshot
out = P(a.out).resolve()
out.mkdir(parents=True,exist_ok=True)
tracked = subprocess.check_output(["git","ls-files","lean"],text=True).splitlines()
modules = {p[5:-5].replace("/","."):root/p for p in tracked if p.endswith(".lean")}
targets = sorted(n for n in modules if n.startswith("SpecialImaginaryPoint."))
assert len(targets)==207, len(targets)
assigned = targets[a.shard::a.shards]
assert assigned
(out/"inventory.json").write_text(json.dumps({"snapshot":a.snapshot,"all_targets":targets,"assigned":assigned},indent=2))
lean = root/"lean"
build = lean/".lake/build/lib/lean"
imports = re.compile(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)")
errors = re.compile(r"(?m)(?:^|\s)error(?:\([^)]+\))?:|declaration uses ['\x60]?sorry|sorryAx|Lean\.ofReduceBool")
allow = {"propext","Classical.choice","Quot.sound"}
seen, active, failed = set(),set(),{}
def dependency_names(p):
    s=p.read_text(encoding="utf-8")
    # Parse ordinary import lines, including public and meta imports.
    # Only names resolving to an existing tracked local source are compiled.
    for m in imports.finditer(s):
        for token in m[1].split():
            if token in modules:
                yield token
def run(cmd,log):
    with log.open("w",encoding="utf-8") as f:
        q=subprocess.run(cmd,cwd=lean,stdout=f,stderr=subprocess.STDOUT,text=True)
    s=log.read_text(errors="replace")
    if q.returncode or errors.search(s):
        print(f"--- {log.name}: diagnostic tail ---",flush=True)
        print(s[-12000:],flush=True)
        raise RuntimeError(f"{log.name}: exit={q.returncode}, forbidden/error output={bool(errors.search(s))}")
    for ax in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",s):
        if not set(v.strip() for v in ax.split(",") if v.strip()) <= allow:
            raise RuntimeError(f"{log.name}: unapproved axiom {ax}")
    return s
def compile_module(n):
    if n in seen:return
    if n in failed:raise RuntimeError(f"dependency {n} failed: {failed[n]}")
    if n in active:raise RuntimeError(f"import cycle {n}")
    active.add(n)
    try:
        for dep in dependency_names(modules[n]):
            if dep!=n:compile_module(dep)
        dest=build/(n.replace(".","/")+".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        run(["lake","env","lean","-o",str(dest),str(modules[n].relative_to(lean))],out/(n+".compile.log"))
        seen.add(n)
        print("COMPILED",n,flush=True)
    except Exception as e:
        failed[n]=str(e)
        raise
    finally:active.remove(n)
audit = """import MODULE
import Lean
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? \`MODULE | throwError "module index unavailable"
  let mut count : Nat := 0
  for (n, info) in env.constants.toList do
    if env.getModuleIdxFor? n == some idx && (info.isTheorem || info.isAxiom) then
      let axs ← collectAxioms n
      let approved := [\`propext, \`Classical.choice, \`Quot.sound]
      for ax in axs do
        unless approved.contains ax do
          throwError "M14 unapproved axiom {ax} in {n}"
      logInfo m!"M14_AXIOMS|{n}|{axs.toList}"
      logInfo m!"M14_TYPE|{n}|{info.type}"
      count := count + 1
  logInfo m!"M14_COUNT|{toString count}"
"""
# Backticks are ordinary Lean name quotations, not escaped characters.
audit=audit.replace("\\\x60","\x60")
results=[]
for n in assigned:
    rec={"module":n,"blob":subprocess.check_output(["git","rev-parse",f"HEAD:{modules[n].relative_to(root)}"],text=True).strip()}
    try:
        compile_module(n)
        wrapper=lean/"M14SnapshotAuditTemp.lean"
        wrapper.write_text(audit.replace("MODULE",n),encoding="utf-8")
        log=out/(n+".axioms.log")
        s=run(["lake","env","lean",wrapper.name],log)
        counts=re.findall(r"M14_COUNT\|(\d+)",s)
        names=re.findall(r"M14_AXIOMS\|([^|\n]+)\|",s)
        assert len(counts)==1 and int(counts[0])==len(names)==len(set(names)),(n,counts,len(names))
        rec.update(status="pass",theorems=int(counts[0]),names=names)
        print("AUDITED",n,counts[0],flush=True)
    except Exception as e:
        rec.update(status="fail",error=str(e))
        print("FAILED",n,str(e),flush=True)
    results.append(rec)
    (out/"results.json").write_text(json.dumps(results,indent=2))
assert len(results)==len(assigned)
assert all(r["status"]=="pass" for r in results),[r for r in results if r["status"]!="pass"]
print("SHARD PASS",a.shard,"modules",len(results),"theorem constants",sum(r["theorems"] for r in results))
