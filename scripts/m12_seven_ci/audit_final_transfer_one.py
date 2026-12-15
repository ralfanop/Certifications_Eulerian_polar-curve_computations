"""Independent exact-head audits of the 100 distinct additional transfer declarations.

Each workflow independently checks one declaration resolved from the exact head. The earlier 350 selected
declarations are excluded using their immutable historical source commit.
These are dependency audits, not a replacement for the original final gate.
"""
import json, os, re, subprocess, sys
from pathlib import Path
import audit

assert audit.output(['git','rev-parse','HEAD']) == os.environ['M12_HEAD']
manifest=json.loads((audit.D/'final_transfer_100.json').read_text())
rows=manifest['entries']
assert len(rows)==100 and [r['index'] for r in rows]==list(range(351,451))
assert len({r['declaration'] for r in rows})==100
index=int(sys.argv[1])
assert 351<=index<=450
prior=manifest['previous_audit_head']
if subprocess.run(['git','cat-file','-e',prior+'^{commit}'],cwd=audit.ROOT).returncode:
    audit.run(['git','fetch','--no-tags','origin',prior])
# Reconstruct the previous audit's selection without changing its ordering.
prefix='lean/EulerianGrothendieck/UniformLanczos/'
paths=audit.output(['git','ls-tree','-r','--name-only',prior,'--',prefix]).splitlines()
paths=[p for p in paths if p.endswith('.lean') and str(Path(p).parent)+'/'==prefix]
tracked=[p for p in paths if Path(p).name.startswith('M12')]
priority=re.compile(r'Metric|Walk|Contour|Admissible|Followup|Canonical|Rate|Cutoff|Gaussian')
seen=set()
previous=[]
for path in sorted(tracked,key=lambda p:(not bool(priority.search(Path(p).stem)),p))+sorted(set(paths)-set(tracked)):
    src=audit.output(['git','show',prior+':'+path])
    for name in re.findall(r'^#print axioms (\S+)\s*$',src,re.M):
        short=name.rsplit('.',1)[-1]
        if name in seen or not re.search(r'^theorem '+re.escape(short)+r'\b',src,re.M):
            continue
        seen.add(name)
        previous.append(name)
    if len(previous)>=350 and path not in tracked:
        break
assert len(previous)>=350
# A comparison of divergent branches reports additions relative to their
# merge base, not relative to the previous audit head. Select the actual
# non-overlapping targets from the exact checked-out source instead.
excluded=set(previous[:350])
selected=[]
chosen=set()
def add(module,name):
    if name in excluded or name in chosen:
        return
    path=audit.EG/(module.replace('.','/')+'.lean')
    if not path.is_file():
        return
    src=path.read_text()
    if not re.search(r'^#print axioms '+re.escape(name)+r'\s*$',src,re.M):
        return
    if not re.search(r'^theorem '+re.escape(name.rsplit('.',1)[-1])+r'\b',src,re.M):
        return
    selected.append({'module':module,'declaration':name})
    chosen.add(name)
# First retain every genuinely new target from the original priority list.
for candidate in rows:
    add(candidate['module'],candidate['declaration'])
# Fill the remaining slots from actual tracked declarations, preferring
# newly introduced M12 metric/cutoff modules, then other M12 modules.
current=audit.output(['git','ls-files',prefix+'*.lean']).splitlines()
current=[p for p in current if p.endswith('.lean') and str(Path(p).parent)+'/'==prefix]
historical=set(paths)
def key(p):
    stem=Path(p).stem
    return (p in historical,not bool(priority.search(stem)),not stem.startswith('M12'),p)
for path in sorted(current,key=key):
    if len(selected)>=100:
        break
    src=(audit.ROOT/path).read_text()
    for name in re.findall(r'^#print axioms (\S+)\s*$',src,re.M):
        if len(selected)>=100:
            break
        add('UniformLanczos.'+Path(path).stem,name)
assert len(selected)==100, ('insufficient distinct additional targets',len(selected))
assert len(chosen)==100 and not excluded.intersection(chosen)
selected=[{'index':351+i,**r} for i,r in enumerate(selected)]
(audit.LOG/'final-transfer-resolved-manifest.json').write_text(json.dumps({
    'head':os.environ['M12_HEAD'],'prior_head':prior,
    'excluded_count':len(excluded),'entries':selected},indent=2)+'\n')
row=selected[index-351]
module=row['module']
name=row['declaration']
tag=f'm12-final-transfer-{index}'
(audit.LOG/(tag+'-manifest.json')).write_text(json.dumps({'head':os.environ['M12_HEAD'],**row},indent=2)+'\n')
audit.shell('stage',audit.EG)
audit.pinned()
source=(audit.EG/(module.replace('.','/')+'.lean')).read_text()
assert not re.search(audit.SRC_BAD,source,re.M),module
assert re.search(r'^#print axioms '+re.escape(name)+r'\s*$',source,re.M),name
audit.run(['lake','build',module],audit.EG,tag+'-build.log')
probe=audit.LOG/(tag+'-audit.lean')
probe.write_text('import '+module+'\n#print axioms '+name+'\n')
audit.audit_names(audit.run(['lake','env','lean',str(probe)],audit.EG,tag+'-axioms.log'),[name])
print('INDEPENDENT FINAL TRANSFER AUDIT',index,name)
