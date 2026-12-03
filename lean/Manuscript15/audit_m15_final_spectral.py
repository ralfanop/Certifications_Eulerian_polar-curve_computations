#!/usr/bin/env python3
"""Compile the exact combined M15 source snapshot, including all its local imports."""
from pathlib import Path
import re, subprocess, sys, json, hashlib
root=Path("Manuscript15")
out=Path("/tmp/m15-gravity-final-cumulative-audit-20261202")
out.mkdir(parents=True,exist_ok=True)
targets=["PeriodicGraphFinalBridge20261202","PeriodicReciprocalEquiv20261202","PeriodicPhysicalReciprocalSpectrum20261202","PeriodicStaticPairProjection20261202","PeriodicWeightedParityEigenGap20261202"]
visited=set()
visiting=set()
order=[]
def visit(name):
    if name in visited: return
    if name in visiting: raise RuntimeError("cyclic local import: "+name)
    visiting.add(name)
    p=root/(name+".lean")
    if not p.is_file(): raise RuntimeError("missing local dependency: "+str(p))
    src=p.read_text()
    for dep in re.findall(r"(?m)^import Manuscript15\.([A-Za-z0-9_]+)\s*$",src):
        visit(dep)
    visiting.remove(name); visited.add(name); order.append(name)
for name in targets: visit(name)
count=0
manifest={}
for name in order:
    p=root/(name+".lean")
    src=p.read_text()
    manifest[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
    cmd=["lake","env","lean","-M16768","-o",str(Path(".lake/build/lib/lean/Manuscript15")/(name+".olean")),str(p)]
    result=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (out/(name+".log")).write_text(result.stdout)
    print(result.stdout,flush=True)
    if result.returncode or re.search(r"sorryAx|Lean\.ofReduceBool|error:|declaration uses 'sorry'",result.stdout):
        raise RuntimeError("kernel audit failed: "+name)
    names=re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",src)
    for theorem in names:
        m=re.search(re.escape("'"+theorem+"'")+r" depends on axioms: \[([^\]]*)\]",result.stdout,re.S)
        if m:
            assert {x.strip() for x in m.group(1).split(",") if x.strip()} <= {"propext","Classical.choice","Quot.sound"}, (theorem,m.group(1))
        else:
            assert "'"+theorem+"' does not depend on any axioms" in result.stdout,theorem
        count+=1
    assert len(names)==len(set(names)),name
    if name in targets: assert names,name
(out/"manifest.json").write_text(json.dumps({"compiled_modules":order,"source_sha256":manifest,"axiom_records":count},indent=2))
print("M15 cumulative audit:",len(order),"modules,",count,"printed axiom records")
