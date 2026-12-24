"""Replay the exact, pinned source closure and inspect every named theorem.
Semantic scopes are recorded separately, not inferred from axiom checks.
"""
import csv, hashlib, json, os, re, subprocess, sys
from pathlib import Path

ALLOW = {'propext','Classical.choice','Quot.sound'}
PREFIX = 'M15_Jost522_'
GROUPS = {
    'concrete-green': ['ConcreteGreen'],
    'weighted-inverse': ['Sandwich'],
    'weighted-apex': ['WeightedApex'],
    'radius-geometry': ['RadiusGeometry'],
    'astra-complex-bridge': ['AstraBridge'],
}
def group_roots(group):
    return [n if n.startswith('M15_') else PREFIX+n for g in
        (GROUPS if group=='all' else [group]) for n in GROUPS[g]]
def load(root):
    pins=json.loads((root/'M15_Jost522_ConcreteDependencies.json').read_text())
    for filename,expected in pins.items():
        assert hashlib.sha256((root/filename).read_bytes()).hexdigest()==expected, filename
    frozen=json.loads((root/'M15_Jost522_AstraSources.json').read_text())
    src={**frozen['sources'], **{p.stem:p.read_text() for p in root.glob(PREFIX+'*.lean')}}
    astra=json.loads((root/'M15_Jost522_ConcreteAstra21Sources.json').read_text())
    for module,record in astra.items():
        original=re.sub(r'^import M15_Jost522_Astra21_(\w+)$',r'import \1',record['source'],flags=re.M)
        assert hashlib.sha256(original.encode()).hexdigest()==record['original_sha256'],module
        src[module]=record['source']
    ledger=json.loads((root/'M15_Jost522_ConcreteTheorems.json').read_text())
    assert set(ledger) <= set(src)
    assert len({n for v in ledger.values() for n in v}) == sum(map(len,ledger.values()))
    valid={n for v in ledger.values() for n in v}
    with (root/'M15_Jost522_ConcreteSemanticDelta.csv').open() as f:
        for row in csv.DictReader(f):
            assert set(row['declarations'].split('; ')) <= valid
            assert row['status'] in ('exact','conditional_operator','partial')
            assert row['remaining_gap'] and row['verified_scope']
    return src,ledger
def closure(src,roots):
    seen=set(); plan=[]; external=set()
    def visit(mod):
        if mod in seen:return
        seen.add(mod)
        for imp in re.findall(r'^import\s+([\w.]+)\s*$',src[mod],re.M):
            if imp in src:visit(imp)
            else:
                assert imp.startswith('Mathlib.'),imp
                external.add(imp)
        plan.append(mod)
    for mod in roots:visit(mod)
    return plan,sorted(external)
def run(src,ledger,plan,work):
    work=work.resolve();work.mkdir(parents=True,exist_ok=True)
    assert not any(work.glob('*.olean')), 'Use a fresh work directory'
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(work)]+[str(Path(p).resolve())
        for p in env.get('LEAN_PATH','').split(os.pathsep) if p])
    def lean(args):
        proc=subprocess.run(['lean','-DwarningAsError=true',*args],cwd=work,env=env,
                            text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(proc.stdout,end='',flush=True)
        proc.check_returncode()
        assert not re.search(r'error:|sorryAx|declaration uses .sorry.|Lean\.ofReduceBool',proc.stdout)
        return proc.stdout
    for m in plan:
        print('COMPILING',m,flush=True)
        (work/(m+'.lean')).write_text(src[m])
        lean(['-o',m+'.olean',m+'.lean'])
    names=[n for m in plan for n in ledger.get(m,[])]
    assert names
    audit='\n'.join('import '+m for m in plan)+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n'
    (work/'FredholmAudit.lean').write_text(audit)
    result=lean(['FredholmAudit.lean'])
    found={}
    for name,a in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",result):
        assert name not in found,name
        found[name]={x.strip() for x in a.split(',') if x.strip()}
    assert set(found)==set(names),(set(names)-set(found),set(found)-set(names))
    assert all(a<=ALLOW for a in found.values()), found
    print(f'PASS {len(names)} named declarations, {len(plan)} source modules; standard axioms only.',flush=True)
if __name__=='__main__':
    mode,directory,group,*args=sys.argv[1:]
    src,ledger=load(Path(directory))
    plan,ext=closure(src,group_roots(group))
    if mode=='imports':print('\n'.join(ext))
    elif mode=='run':run(src,ledger,plan,Path(args[0]))
    else: raise ValueError(mode)
