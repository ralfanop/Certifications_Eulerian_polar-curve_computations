"""Independent exact-head audit for one additional M12 declaration."""
import json, os, re, subprocess, sys
from pathlib import Path
import audit

assert audit.output(['git','rev-parse','HEAD'])==os.environ['M12_HEAD']
index=int(sys.argv[1])
assert 1<=index<=200
tracked=subprocess.check_output(['git','ls-files','lean/EulerianGrothendieck/UniformLanczos/M12*.lean'],text=True).splitlines()
priority=re.compile(r'Metric|Walk|Contour|Admissible|Followup|Canonical|Rate|Cutoff|Gaussian')
rows=[]
seen=set()
def collect(paths):
    for path in paths:
        src=Path(path).read_text()
        for name in re.findall(r'^#print axioms (\S+)\s*$',src,re.M):
            short=name.rsplit('.',1)[-1]
            if name in seen or not re.search(r'^theorem '+re.escape(short)+r'\b',src,re.M):
                continue
            seen.add(name)
            rows.append({'module':Path(path).stem,'declaration':name})
collect(sorted(tracked,key=lambda p:(not bool(priority.search(Path(p).stem)),p)))
assert len(rows)>=150
previous={x['declaration'] for x in rows[:150]}
extra=subprocess.check_output(['git','ls-files','lean/EulerianGrothendieck/UniformLanczos/*.lean'],text=True).splitlines()
collect(sorted(set(extra)-set(tracked)))
additional=rows[150:350]
assert len(additional)==200
assert not previous.intersection(x['declaration'] for x in additional)
assert len({x['declaration'] for x in additional})==200
row=additional[index-1]
module=row['module']
name=row['declaration']
tag=f'm12-independent-{index:03d}'
(audit.LOG/(tag+'-manifest.json')).write_text(json.dumps({'head':os.environ['M12_HEAD'],'index':index,**row},indent=2)+'\n')
audit.shell('stage',audit.EG)
audit.pinned()
source=(audit.EG/'UniformLanczos'/(module+'.lean')).read_text()
assert not re.search(audit.SRC_BAD,source,re.M),module
assert re.search(r'^#print axioms '+re.escape(name)+r'\s*$',source,re.M)
qualified='UniformLanczos.'+module
audit.run(['lake','build',qualified],audit.EG,tag+'-build.log')
probe=audit.LOG/(tag+'-audit.lean')
probe.write_text('import '+qualified+'\n#print axioms '+name+'\n')
audit.audit_names(audit.run(['lake','env','lean',str(probe)],audit.EG,tag+'-axioms.log'),[name])
print('INDEPENDENT EXACT HEAD KERNEL AUDIT',index,name)
