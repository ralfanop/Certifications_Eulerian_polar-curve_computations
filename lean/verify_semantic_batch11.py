"""Replay recovered Lean modules in isolated namespaces and check named kernel reports.
The ledger records human-reviewed statement correspondence and open obligations, not automatic TeX equivalence.
"""
import csv, hashlib, json, os, re, subprocess, sys
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def load(root):
    d=json.loads((root/'Batch11Sources.json').read_text())
    src,plans=d['sources'],d['plans']
    ledger=list(csv.DictReader((root/'M15_semantic_delta_batch11.csv').open(encoding='utf-8-sig')))
    assert len(ledger)==160 and len({r['label'] for r in ledger})==160
    rows={r['batch11_group']:r for r in ledger}
    assert set(rows)=={f'G{i:03}' for i in range(1,161)}
    for r in ledger:
        m=r['batch11_module'];p=plans[m]
        assert p[-1]==m and len(p)==len(set(p))
        assert all(re.fullmatch(r'[A-Za-z0-9_/]+',k) and k in src for k in p)
        assert sha(json.dumps([[k,src[k]] for k in p],ensure_ascii=False,separators=(',',':')).encode())==r['batch11_source_sha256']
        assert r['batch11_status'] in {'exact','exact_conditional_model','partial'}
        assert r['batch11_verified_scope'] and r['batch11_remaining_gap']
        assert r['edition_15tex_sha256']=='ff09cccecfab03aca38193393a0807b458a5ef61658cddaf8f1b5e6cc083cf9d'
        assert all(re.fullmatch(r'[0-9a-f]{64}',r[k]) for k in ('source_SHA256','source_file_sha256'))
    return src, plans, rows
def family(k):
    if k.startswith('Alfano/Lean/'): return 'Alfano/Lean',k.removeprefix('Alfano/Lean/')
    return tuple(k.split('/',1))
def audit(txt,names):
    assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool|declaration uses .sorry.',txt),txt[-4000:]
    reports={}
    for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",txt):
        assert name not in reports
        reports[name]=set(x.strip() for x in ax.split(',')) if ax else set()
    for name in re.findall(r"'([^']+)' does not depend on any axioms",txt):
        assert name not in reports
        reports[name]=set()
    assert set(reports)==set(names),(reports,names)
    assert all(a<={'propext','Classical.choice','Quot.sound'} for a in reports.values()),reports
    print(f'{len(reports)} declaration(s) checked; standard axiom allowlist only.')
def checked_lean(args, **kwargs):
    proc=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,**kwargs)
    if proc.returncode:
        print(proc.stdout,flush=True)
        proc.check_returncode()
    return proc

def run(src, plan, r, work):
    # Lake can export relative package paths. Resolve them in the Lake project
    # before any subprocess changes its working directory to the proof tree.
    os.environ['LEAN_PATH']=os.pathsep.join(
        str(Path(entry).resolve()) for entry in os.environ.get('LEAN_PATH','').split(os.pathsep)
        if entry
    )
    work=work.resolve();work.mkdir(parents=True,exist_ok=True)
    names=r['batch11_declarations'].split(' | ')
    m=r['batch11_module']
    prints='\n'+'\n'.join('#print axioms '+n for n in names)+'\n'
    if m.startswith(('Replay/','New/')):
        p=work/'Batch11Group.lean';p.write_text(src[m]+prints)
        c=checked_lean(['lean',str(p)],cwd=work)
    else:
        proofs=work/'proofs';proofs.mkdir(exist_ok=True)
        for k in plan:
            path=proofs/(k+'.lean');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(src[k])
        for k in plan:
            f,mod=family(k);cwd=proofs/f
            env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(cwd),str(proofs/'Suspension'),env.get('LEAN_PATH','')])
            proc=subprocess.run(['lean','-o',mod+'.olean',mod+'.lean'],cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if proc.returncode: print(proc.stdout);proc.check_returncode()
            assert not re.search(r'error:|declaration uses .sorry.',proc.stdout),proc.stdout
        f,mod=family(m);cwd=proofs/f
        env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(cwd),str(proofs/'Suspension'),env.get('LEAN_PATH','')])
        p=cwd/'Batch11Audit.lean';p.write_text('import '+mod.replace('/','.')+prints)
        c=checked_lean(['lean',p.name],cwd=cwd,env=env)
    print(c.stdout)
    audit(c.stdout,names)
    print('Label:',r['label'],'status:',r['batch11_status'])
    print('Verified scope:',r['batch11_verified_scope'])
    print('Remaining gap:',r['batch11_remaining_gap'])
if __name__=='__main__':
    mode,root,g,*args=sys.argv[1:];src,plans,rows=load(Path(root));r=rows[g];plan=plans[r['batch11_module']]
    if mode=='imports':
        print('\n'.join(sorted({imp for k in plan for imp in re.findall(r'^import\s+(Mathlib(?:\.[A-Za-z0-9_.]+)?)\s*$',src[k],re.M)})))
    elif mode=='run':run(src,plan,r,Path(args[0]))
    else:raise ValueError(mode)
