"""Replay the exact source closure and audit one named Lean declaration per CI job.
The separate semantic delta records reviewed scopes and gaps; kernel-only jobs
do not establish correspondence with a manuscript statement.
"""
import csv, hashlib, json, os, re, subprocess, sys
from pathlib import Path
from collections import Counter, defaultdict
EDITION='ff09cccecfab03aca38193393a0807b458a5ef61658cddaf8f1b5e6cc083cf9d'
ALLOW={'propext','Classical.choice','Quot.sound'}
def sha(b): return hashlib.sha256(b).hexdigest()
def pieces(t): return t.split(' | ') if t else []
def load(root):
    d=json.loads((root/'Batch12Sources.json').read_text())
    src,plans=d['sources'],d['plans']
    ledger=list(csv.DictReader((root/'M15_batch12_kernel_register.csv').open(encoding='utf-8-sig')))
    assert len(ledger)==1000 and len({r['declaration'] for r in ledger})==1000
    assert len({r['statement_sha256'] for r in ledger})==1000
    rows={r['group']:r for r in ledger}
    assert set(rows)=={f'G{i:04}' for i in range(1,1001)}
    assert set(plans)=={r['module'] for r in ledger}
    assert set(src)=={k for p in plans.values() for k in p}
    hashes={}
    for m,p in plans.items():
        assert p[-1]==m and len(p)==len(set(p))
        assert all(re.fullmatch(r'[A-Za-z0-9_/]+',k) and k in src for k in p)
        hashes[m]=sha(json.dumps([[k,src[k]] for k in p],ensure_ascii=False,separators=(',',':')).encode())
    refs=defaultdict(set)
    delta=list(csv.DictReader((root/'M15_semantic_delta_batch12.csv').open(encoding='utf-8-sig')))
    assert len(delta)==51 and len({r['label'] for r in delta})==51
    for r in delta:
        assert r['batch12_status'] in {'exact','exact_conditional_model','partial'}
        assert r['batch12_verified_scope'] and r['batch12_remaining_gap']
        assert r['edition_15tex_sha256']==EDITION
        assert all(re.fullmatch(r'[0-9a-f]{64}',r[k]) for k in ('source_SHA256','source_file_sha256'))
        m=r['batch12_module']
        assert hashes[m]==r['batch12_source_sha256']
        groups=pieces(r['batch12_groups']); names=pieces(r['batch12_declarations'])
        assert groups and len(groups)==len(names)==len(set(groups))
        for g,n in zip(groups,names):
            j=rows[g]
            assert j['module']==m and j['declaration']==n and j['role']=='semantic_witness'
            refs[g].add(r['label'])
    for r in ledger:
        m=r['module']; assert hashes[m]==r['source_sha256']
        assert r['edition_15tex_sha256']==EDITION
        assert r['role'] in {'semantic_witness','kernel_support_unmapped','prior_review_regression'}
        assert set(pieces(r['axioms']))<=ALLOW
        assert set(pieces(r['semantic_labels']))==refs[r['group']]
        assert (r['role']=='semantic_witness')==bool(refs[r['group']])
        assert all(re.fullmatch(r'[0-9a-f]{64}',r[k]) for k in ('statement_sha256','source_sha256','local_test_sha256','local_log_sha256'))
        assert r['local_test_sha256']==d['metadata'][m]['local_test_sha256']
        assert r['local_log_sha256']==d['metadata'][m]['local_log_sha256']
        assert r['origin_kind']==d['metadata'][m]['kind']
        assert r['origin']==d['metadata'][m]['origin']
        assert d['metadata'][m]['local_exit']==0
    return src,plans,rows
def family(k):
    k=k.removeprefix('Archive/')
    if k.startswith('Alfano/Lean/'): return 'Alfano/Lean',k.removeprefix('Alfano/Lean/')
    return tuple(k.split('/',1))
def reports(txt):
    result={}
    for n,a in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",txt):
        assert n not in result, n
        result[n]=set(x.strip() for x in a.split(',') if x.strip())
    return result
def audit(txt,rows):
    assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool|declaration uses .sorry.',txt),txt[-4000:]
    found=reports(txt)
    expected={r['declaration']:set(pieces(r['axioms'])) for r in rows}
    assert found==expected,(found,expected)
    assert all(a<=ALLOW for a in found.values())
    print(f'{len(found)} declaration(s) checked; exact standard-axiom reports match local ledger.')
def checked_lean(args,**kwargs):
    proc=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,**kwargs)
    if proc.returncode:
        print(proc.stdout,flush=True);proc.check_returncode()
    assert not re.search(r'error:|declaration uses .sorry.',proc.stdout),proc.stdout
    return proc
def run(src,plan,rows,work):
    # Resolve Lake's potentially relative paths before entering proof directories.
    os.environ['LEAN_PATH']=os.pathsep.join(str(Path(e).resolve()) for e in os.environ.get('LEAN_PATH','').split(os.pathsep) if e)
    work=work.resolve();work.mkdir(parents=True,exist_ok=True)
    m=rows[0]['module'];assert all(r['module']==m for r in rows)
    prints='\n'+'\n'.join('#print axioms '+r['declaration'] for r in rows)+'\n'
    if not m.startswith('Archive/'):
        p=work/'Batch12Group.lean';p.write_text(src[m]+prints)
        c=checked_lean(['lean',str(p)],cwd=work)
    else:
        proofs=work/'proofs';proofs.mkdir(exist_ok=True)
        for k in plan:
            path=proofs/(k.removeprefix('Archive/')+'.lean');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(src[k])
        for k in plan:
            f,mod=family(k);cwd=proofs/f
            env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(cwd),str(proofs/'Suspension'),env.get('LEAN_PATH','')])
            checked_lean(['lean','-o',mod+'.olean',mod+'.lean'],cwd=cwd,env=env)
        f,mod=family(m);cwd=proofs/f
        env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(cwd),str(proofs/'Suspension'),env.get('LEAN_PATH','')])
        p=cwd/'Batch12Audit.lean';p.write_text('import '+mod.replace('/','.')+prints)
        c=checked_lean(['lean',p.name],cwd=cwd,env=env)
    print(c.stdout);audit(c.stdout,rows)
    for r in rows: print(r['group'],r['role'],r['semantic_labels'] or '(no new semantic correspondence)')
if __name__=='__main__':
    mode,root,*arg=sys.argv[1:];src,plans,rows=load(Path(root))
    if mode=='validate':
        print('Validated',len(rows),'unique jobs;',len(plans),'module roots; roles:',dict(Counter(r['role'] for r in rows.values())))
    elif mode=='imports':
        plan=plans[rows[arg[0]]['module']]
        print('\n'.join(sorted({imp for k in plan for imp in re.findall(r'^import\s+(Mathlib(?:\.[A-Za-z0-9_.]+)?)\s*$',src[k],re.M)})))
    elif mode=='run':
        r=rows[arg[0]];run(src,plans[r['module']],[r],Path(arg[1]))
    elif mode=='run-module':
        # Local equivalence preflight: one identical source compilation for all
        # selected declarations from the same module.
        m=arg[0];run(src,plans[m],[r for r in rows.values() if r['module']==m],Path(arg[1]))
    else: raise ValueError(mode)
