"""M12 acceptance checks; the recurrence audit has four independent jobs; no classical theorem is re-proved.
A missing final declaration/semantic crosswalk fails closed."""
import hashlib, json, os, re, subprocess, sys, tempfile, zipfile
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
EG=ROOT/"lean/EulerianGrothendieck"
LEANS=ROOT/"lean"
D=Path(__file__).parent
LOG=ROOT/"m12-seven-logs"
LOG.mkdir(exist_ok=True)
T=json.loads((D/"targets.json").read_text())
STANDARD={"propext","Classical.choice","Quot.sound"}
BAD=r"\bsorryAx\b|\bLean\.ofReduceBool\b|\.lean:\d+:\d+: error|declaration uses .sorry."
SRC_BAD=r"^\s*(axiom|opaque)\b|\b(sorry|admit|native_decide)\b"

def run(args,cwd=ROOT,log=None):
    print("+",*map(str,args),flush=True)
    if log is None:
        subprocess.run(args,cwd=cwd,check=True)
        return
    with (LOG/log).open("w") as f:
        p=subprocess.Popen(args,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
        for line in p.stdout:
            print(line,end="",flush=True)
            f.write(line)
        if p.wait()!=0: raise RuntimeError("failed: "+str(args))
    return (LOG/log).read_text()

def output(args,cwd=ROOT):
    return subprocess.check_output(args,cwd=cwd).decode().strip()

def shell(name,cwd):
    run(["bash",str(D/(name+".sh"))],cwd,name+".log")

def audit_names(log,names):
    assert not re.search(BAD,log), "nonstandard axiom or compile error"
    for name in names:
        m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
        if m:
            assert {x.strip() for x in m[1].split(",") if x.strip()}<=STANDARD,(name,m[1])
        else:
            assert "'"+name+"' does not depend on any axioms" in log,name
        print("AXIOM AUDIT SUCCESS",name)

def pinned():
    assert (EG/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.24.0"
    run(["lake","exe","cache","get"],EG)
    assert output(["git","rev-parse","HEAD"],EG/".lake/packages/mathlib").startswith("f897ebcf")

def check_modules(names,tag):
    modules=["UniformLanczos."+x for x in names]
    for n in names:
        src=(EG/"UniformLanczos"/(n+".lean")).read_text()
        assert not re.search(SRC_BAD,src,re.M),n
    run(["lake","build",*modules],EG,tag+"-build.log")
    reports=[]
    for n in names:
        reports+=re.findall(r"^#print axioms (\S+)$",(EG/"UniformLanczos"/(n+".lean")).read_text(),re.M)
    assert reports and len(set(reports))==len(reports)
    probe="\n".join("import "+m for m in modules)+"\n"+"\n".join("#print axioms "+n for n in reports)+"\n"
    f=LOG/(tag+"-audit.lean")
    f.write_text(probe)
    audit_names(run(["lake","env","lean",str(f)],EG,tag+"-axioms.log"),reports)

def final_gate(key):
    q=T["contracts"][key]
    cm=q.get("contractModule","UniformLanczos.Theorem516Contract20261205")
    for m in [cm,q["module"]]:
        p=EG/(m.replace(".","/")+".lean")
        if not p.is_file():
            raise RuntimeError("OPEN MATHEMATICAL OBLIGATION: missing "+str(p.relative_to(ROOT)))
        assert not re.search(SRC_BAD,p.read_text(),re.M),m
    run(["lake","build",cm,q["module"]],EG,key+"-final-build.log")
    f=LOG/(key+"-gate.lean")
    f.write_text("import "+cm+"\nimport "+q["module"]+"\nexample : "+q["contract"]+" := "+q["proof"]+"\n#print axioms "+q["proof"]+"\n")
    audit_names(run(["lake","env","lean",str(f)],EG,key+"-final.log"),[q["proof"]])

def arb_reuse():
    for rid,sha,aid,digest,path in T["arb"]:
        prior=json.loads(output(["gh","api",f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{rid}"]))
        assert prior["head_sha"]==sha and prior["conclusion"]=="success",rid
        run(["git","fetch","--no-tags","origin",sha])
        assert output(["git","rev-parse",f"{sha}:{path}"])==output(["git","rev-parse",f"HEAD:{path}"]),path
        ep=f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{aid}"
        meta=json.loads(output(["gh","api",ep]))
        assert not meta["expired"] and meta["digest"]=="sha256:"+digest and meta["workflow_run"]["id"]==rid,aid
        z=LOG/(str(aid)+".zip")
        with z.open("wb") as out:
            subprocess.run(["gh","api",ep+"/zip"],cwd=ROOT,stdout=out,check=True)
        assert hashlib.sha256(z.read_bytes()).hexdigest()==digest,aid
        with zipfile.ZipFile(z) as zz:
            assert zz.testzip() is None and zz.namelist(),aid
        print("AUTHENTICATED EXISTING CERTIFICATE",rid,aid,path)
    run(["python3",str(ROOT/"scripts/m12_verify_archived_records.py"),str(LOG)])
    p=ROOT/"docs/manuscript12/M12_NUMERICAL_CROSSWALK.json"
    if not p.is_file():
        raise RuntimeError("OPEN: complete numerical equation/value/rounding-cell crosswalk not deposited")
    data=json.loads(p.read_text())
    assert data["source"]=="12.tex"
    assert data["uncovered"]==[] and len(data["entries"])==48 and len(data["new_entries"])==8
    run(["python3",str(ROOT/"scripts/m12_eight_scalar_arb_20261208.py"),str(LOG)],log="m12-eight-scalars.log")
    run(["python3",str(ROOT/"scripts/m12_verify_numerical_crosswalk.py"),str(LOG)],log="m12-numerical-crosswalk.log")

def main(key):
    assert output(["git","rev-parse","HEAD"])==os.environ["M12_HEAD"]
    if key=="saddlepoint":
        pinned()
        check_modules(["ActualManuscriptGaussianCoefficients20261204","ActualCanonicalDerivativeCoefficients20261204","ActualCanonicalTruncation20261204","ActualLogCoefficientExtraction20261204","Theorem515CanonicalParity20261206","Theorem515HolomorphicCoefficients20261206","Theorem515CommonHolomorphic20261206","Theorem515Final20261206"],key)
    elif key=="recurrence":
        shell("stage",EG)
        pinned()
        check_modules(["Theorem516AnalyticProfiles20261205","Theorem516MRSAnalytic20261206","Theorem516CommonContour20261206","Theorem516SmoothProfiles20261206","Theorem516ProfileBounds20261206","Theorem516SmoothFreud20261206","Theorem516FreudAssembly20261206","Theorem516FreudSeminorm20261206","ActualContourAffine20261205","ActualFourierCauchy20261205","ActualLocalizedRemainder20261205","ActualFiniteJetDefect20261205","ActualResolventAssembly20261205","ActualLocalRecursionUniqueness20261205","ActualJetConvolution20261205","Theorem516BondTaylor20261205","Theorem516FrozenInverse20261205","Theorem516DefectIdentity20261205","ActualStabilityInputs20261205","ActualUniformAssembly20261205"],key)
        # Previously certified operator sources retain their original toolchain.
        shell("frechet",LEANS)
        shell("infinite",LEANS)
        final_gate(key)
    elif key=="recurrence-contour":
        shell("stage",EG)
        pinned()
        check_modules(["Theorem516CommonContour20261206","ActualContourAffine20261205","ActualFourierCauchy20261205"],key)
    elif key=="recurrence-profiles":
        shell("stage",EG)
        pinned()
        check_modules(["Theorem516AnalyticProfiles20261205","Theorem516MRSAnalytic20261206","Theorem516SmoothProfiles20261206","Theorem516SmoothFreud20261206","Theorem516FreudAssembly20261206","Theorem516FreudSeminorm20261206","ActualLocalRecursionUniqueness20261205"],key)
    elif key=="recurrence-stability":
        shell("stage",EG)
        pinned()
        check_modules(["Theorem516ProfileBounds20261206","ActualLocalizedRemainder20261205","ActualFiniteJetDefect20261205","ActualResolventAssembly20261205","ActualJetConvolution20261205","Theorem516BondTaylor20261205","Theorem516FrozenInverse20261205","Theorem516DefectIdentity20261205","ActualStabilityInputs20261205","ActualUniformAssembly20261205"],key)
        shell("frechet",LEANS)
        shell("infinite",LEANS)
    elif key=="recurrence-final":
        shell("stage",EG)
        pinned()
        final_gate("recurrence-conditional")
        print("CONDITIONAL REVISION ONLY: original unconditional FinalStatement remains OPEN; no certificate of the original theorem is claimed.")
    elif key=="walks":
        shell("stage",EG)
        pinned()
        check_modules(["Theorem516WalkMoments20261206","Theorem516ActualWalkAverages20261206","Theorem516ActualBondMoments20261206","Theorem516ActualPairProducts20261206","Theorem516WalkCoefficientTransfer20261208","ActualLocalizedRemainder20261205","ActualInfiniteJetHolomorphy20261208","ActualFrozenHolomorphicDomain20261208","Theorem516ExplicitWalksContract"],key)
        final_gate(key)
    elif key=="krein":
        pinned()
        shell("stage",EG)
        check_modules(["ActualComplexWeightedHilbert20261201","KreinExactContract"],key)
        shell("krein",LEANS)
        final_gate(key)
    elif key=="metric":
        pinned()
        shell("stage",EG)
        check_modules(["ActualLocalizedRemainder20261205","ActualInfiniteJetHolomorphy20261208","ActualFrozenHolomorphicDomain20261208","KreinMetric521Contract"],key)
        final_gate(key)
    elif key=="arb":
        arb_reuse()
    elif key=="acceptance":
        assert os.environ["M12_DEPENDENCIES_OK"]=="true","one or more thematic checks did not pass"
        pinned()
        # The conditional recurrence check cannot certify the original manuscript.
        final_gate("recurrence")
        run(["lake","build","EulerianGrothendieck","EulerianGrothendieck.ExactPolynomialAllOrders","Bridge","V033","V001","UniformLanczos"],EG,"eg-build.log")
        # Keep the previously specified audit's log pathname.
        Path("/tmp/eg-build.log").write_text((LOG/"eg-build.log").read_text())
        shell("egAudit",EG)
        fd=LEANS/"FixedDegreeLanczos"
        run(["lake","update"],fd);run(["lake","exe","cache","get"],fd)
        run(["bash","code/verify_lean_portable.sh"],fd)
        shell("fdAudit",fd)
        p=ROOT/"docs/manuscript12/M12_FINAL_SEMANTIC_CROSSWALK.json"
        if not p.is_file():
            raise RuntimeError("OPEN: whole-manuscript theorem-to-declaration crosswalk")
        run(["python3",str(ROOT/"scripts/m12_verify_final_crosswalk.py"),str(p)])
    else: raise RuntimeError(key)
    print("THEMATIC CHECK PASSED",key)

if __name__=="__main__":
    main(sys.argv[1])
