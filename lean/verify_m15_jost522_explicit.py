"""Recompile exact sources; audit the union of all listed kernel dependencies.

Lean's built-in CollectAxioms traverses each declaration (type and value),
sharing the visited set. The result is precisely the union of the individual
axiom sets. No additional axiom can be hidden by the shared traversal.
"""
import csv, json, os, re, subprocess, sys
from pathlib import Path
import verify_m15_jost522_concrete as core

GROUPS = {"profile":"ExplicitProfile","radius":"ExplicitRadius","potential-apex":"ExplicitPotential"}
def load(root):
    src, ledger = core.load(root)
    new = json.loads((root/"M15_Jost522_ExplicitTheorems.json").read_text())
    assert not set(new) & set(ledger)
    assert set(new) <= set(src)
    valid = {n for v in new.values() for n in v}
    assert len(valid) == sum(map(len,new.values()))
    with (root/"M15_Jost522_ExplicitSemanticDelta.csv").open() as f:
        for row in csv.DictReader(f):
            assert set(row["declarations"].split("; ")) <= valid
            assert row["status"] in ("exact","partial","conditional_operator")
            assert row["verified_scope"] and row["remaining_gap"]
    return src,new

def run(src,ledger,plan,work,already_compiled=False):
    work=work.resolve();work.mkdir(parents=True,exist_ok=True)
    if not already_compiled:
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
        f=work/(m+'.lean')
        if already_compiled:
            assert f.read_text()==src[m] and (work/(m+'.olean')).exists(),m
        else:
            print('COMPILING',m,flush=True)
            f.write_text(src[m])
            lean(['-o',m+'.olean',m+'.lean'])
    names=[n for m in plan for n in ledger.get(m,[])]
    assert names and len(names)==len(set(names))
    audit='import '+plan[-1]+'\nopen Lean Elab Command\nrun_cmd do\n  let names : List Name := ['
    audit+=',\n    '.join('`'+n for n in names)+']\n'
    audit+='''  let env ← getEnv
  for n in names do
    unless (env.find? n).isSome do throwError "Missing declaration {n}"
  let (_, st) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for a in st.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  logInfo m!"PASS {names.length} named declarations: union of kernel dependencies {st.axioms}"
'''
    (work/'ExplicitUnionAudit.lean').write_text(audit)
    result=lean(['ExplicitUnionAudit.lean'])
    assert f'PASS {len(names)} named declarations: union of kernel dependencies' in result
    print(f'PASS {len(names)} named declarations, {len(plan)} source modules; standard axioms only.',flush=True)

if __name__=="__main__":
    mode,root,group,*args=sys.argv[1:]
    src,ledger=load(Path(root))
    plan,ext=core.closure(src,[core.PREFIX+GROUPS[group]])
    if mode=="imports": print("\n".join(ext))
    elif mode in ("run","audit_compiled"): run(src,ledger,plan,Path(args[0]),mode=="audit_compiled")
    else: raise ValueError(mode)
