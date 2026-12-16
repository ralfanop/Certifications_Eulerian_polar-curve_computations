"""Fourth M12 audit batch: 100 distinct additional source declarations.
Reconstruct earlier selection at immutable commits, not the current ordering.
This is an independent kernel audit, not a proof of the final metric contract.
"""
import json, os, re, sys
from pathlib import Path
import audit

HEAD=audit.output(['git','rev-parse','HEAD'])
assert HEAD==os.environ['M12_HEAD']
index=int(sys.argv[1])
assert 451<=index<=550
FIRST350='e3f442889153045ffa282782d982912506d0c7a3'
NEXT100='273537ee44f629ac722a2274ba42dd6ea41abf10'
PREFIX='lean/EulerianGrothendieck/UniformLanczos/'
priority=re.compile(r'Metric|Walk|Contour|Admissible|Followup|Canonical|Rate|Cutoff|Gaussian')
for commit in (FIRST350,NEXT100):
    import subprocess
    if subprocess.run(['git','cat-file','-e',commit+'^{commit}'],cwd=audit.ROOT).returncode:
        audit.run(['git','fetch','--no-tags','origin',commit])

def paths_at(commit):
    paths=audit.output(['git','ls-tree','-r','--name-only',commit,'--',PREFIX]).splitlines()
    return [p for p in paths if p.endswith('.lean') and str(Path(p).parent)+'/'==PREFIX]

def source_at(commit,path):
    return audit.output(['git','show',commit+':'+path])

def names(src):
    for name in re.findall(r'^#print axioms (\S+)\s*$',src,re.M):
        if re.search(r'^theorem '+re.escape(name.rsplit('.',1)[-1])+r'\b',src,re.M):
            yield name

def module_of(path):
    return 'UniformLanczos.'+Path(path).stem

historical=paths_at(FIRST350)
tracked=[p for p in historical if Path(p).name.startswith('M12')]
first_order=sorted(tracked,key=lambda p:(not bool(priority.search(Path(p).stem)),p))+sorted(set(historical)-set(tracked))
first=[]
seen=set()
for path in first_order:
    for name in names(source_at(FIRST350,path)):
        if name not in seen:
            first.append(name)
            seen.add(name)
    if len(first)>=350:
        break
assert len(first)>=350
excluded=set(first[:350])
assert len(excluded)==350

# Reproduce exactly the 351–450 selection from the previous batch.
prior_paths=paths_at(NEXT100)
prior_set=set(prior_paths)
prior_rows=json.loads(source_at(NEXT100,'scripts/m12_seven_ci/final_transfer_100.json'))['entries']
assert len(prior_rows)==100
third=[]
third_names=set()
def add_third(module,name):
    if name in excluded or name in third_names:
        return
    path=PREFIX+module.split('.')[-1]+'.lean'
    if path not in prior_set:
        return
    if name not in set(names(source_at(NEXT100,path))):
        return
    third.append({'module':module,'declaration':name})
    third_names.add(name)

for candidate in prior_rows:
    add_third(candidate['module'],candidate['declaration'])
hist_set=set(historical)
def prior_key(path):
    stem=Path(path).stem
    return (path in hist_set,not bool(priority.search(stem)),not stem.startswith('M12'),path)
for path in sorted(prior_paths,key=prior_key):
    if len(third)>=100:
        break
    for name in names(source_at(NEXT100,path)):
        if len(third)>=100:
            break
        add_third(module_of(path),name)
assert len(third)==100 and len(third_names)==100
assert not excluded.intersection(third_names)
excluded.update(third_names)
assert len(excluded)==450

# Additional manuscript-specific obligations only, not declarations from
# Mathlib or other manuscripts. Prefer contour/recurrence/metric dependencies.
current=paths_at(HEAD)
def current_key(path):
    stem=Path(path).stem
    relevant=bool(priority.search(stem) or re.search(r'Jacobi|Krein|Resolvent|Theorem51[456]|Recurrence|Lanczos|Eulerian|Stieltjes|Taylor|Spectral|Actual',stem))
    return (not relevant,not stem.startswith('M12'),path in prior_set,path)
selected=[]
chosen=set()
for path in sorted(current,key=current_key):
    if len(selected)>=100:
        break
    src=source_at(HEAD,path)
    for name in names(src):
        if len(selected)>=100:
            break
        if name in excluded or name in chosen:
            continue
        chosen.add(name)
        selected.append({'index':451+len(selected),'module':module_of(path),'declaration':name})
assert len(selected)==100, ('insufficient new M12 declarations',len(selected))
assert len(chosen)==100 and not excluded.intersection(chosen)
(audit.LOG/'m12-fourth-batch-resolved-manifest.json').write_text(json.dumps({
    'head':HEAD,'prior_350_head':FIRST350,'prior_100_head':NEXT100,
    'excluded_count':len(excluded),'entries':selected},indent=2)+'\n')
row=selected[index-451]
module=row['module']
name=row['declaration']
tag=f'm12-fourth-batch-{index}'
(audit.LOG/(tag+'-manifest.json')).write_text(json.dumps({'head':HEAD,**row},indent=2)+'\n')
audit.shell('stage',audit.EG)
audit.pinned()
source=(audit.EG/(module.replace('.','/')+'.lean')).read_text()
assert not re.search(audit.SRC_BAD,source,re.M),module
assert name in set(names(source)),name
audit.run(['lake','build',module],audit.EG,tag+'-build.log')
probe=audit.LOG/(tag+'-audit.lean')
probe.write_text('import '+module+'\n#print axioms '+name+'\n')
audit.audit_names(audit.run(['lake','env','lean',str(probe)],audit.EG,tag+'-axioms.log'),[name])
print('INDEPENDENT FOURTH BATCH EXACT HEAD AUDIT',index,name)
