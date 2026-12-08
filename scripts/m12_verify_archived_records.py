"""Verify authenticated M12 archived numerical payloads, not analytic identities.
The caller has already authenticated the source commit, artifact digest and run.
This checks the 48 archived records; it is not a complete manuscript inventory.
"""
import gzip, hashlib, json, sys, zipfile
from pathlib import Path
from fractions import Fraction as Q
sys.set_int_max_str_digits(0)
def read_member(z, name):
    matches = [p for p in z.namelist() if p.rsplit("/",1)[-1] == name]
    assert len(matches)==1, (name,matches)
    return z.read(matches[0])
def rounding(lo,hi,m,d):
    assert lo<=hi
    scale=10**d
    # Exact rational cross multiplication; no floating point.
    assert 2*lo.numerator*scale>(2*m-1)*lo.denominator
    assert 2*hi.numerator*scale<(2*m+1)*hi.denominator
def fixed(folder, aid, filename, names):
    with zipfile.ZipFile(folder/(str(aid)+".zip")) as z:
        rows=[json.loads(x) for x in gzip.decompress(read_member(z,filename)).splitlines()]
    assert len(rows)==len(names) and {x["name"] for x in rows}==set(names)
    for r in rows:
        m=r["rounded_scaled_integer"]
        assert r["fixed_decimal_places"]==1000001
        assert hashlib.sha256(m.encode()).hexdigest()==r["rounded_scaled_integer_sha256"]
        rounding(Q(r["lower_exact_dyadic"]),Q(r["upper_exact_dyadic"]),int(m),1000001)
        print("ARCHIVED ROUNDING CELL PASS",r["name"],flush=True)
    return len(rows)
def table(folder):
    with zipfile.ZipFile(folder/"15125570230.zip") as z:
        t=json.loads(read_member(z,"m12-table-70000.json"))
    assert t["fixed_decimal_places"]==t["significant_digits"]==70000
    rows=[
        ("1/4","0.0178432","0.010828","0.010800","0.010786","0.0000270"),
        ("1/2","0.0303768","0.017171","0.017111","0.017081","0.0000427"),
        ("1","0.0445361","0.017648","0.017602","0.017579","0.0000439"),
        ("2","0.0548091","0.010479","0.010471","0.010466","0.0000262"),
        ("4","0.0598372","0.004340","0.004341","0.004342","0.0000109")]
    expected={}
    for a,f,x,y,z,e in rows:
        expected["F("+a+")"]=(f,7)
        for M,v in zip((100,200,400),(x,y,z)):
            expected["M*E t="+a+" M="+str(M)]=(v,6)
        expected["E t="+a+" M=400"]=(e,7)
    assert len(t["checks"])==25
    assert {r["name"] for r in t["checks"]}==set(expected)
    for r in t["checks"]:
        v,d=expected[r["name"]]
        lo,hi=Q(r["lower"]),Q(r["upper"])
        assert Q(r["printed"])==Q(v)
        rounding(lo,hi,int(Q(v)*10**d),d)
        rounding(lo,hi,int(r["rounded_scaled_integer"]),70000)
        print("TABLE CELL PASS",r["name"],flush=True)
    return 25
def stieltjes(folder):
    names={"Fcrit0","lemniscate_A","stieltjes_quarter_difference",
           "beta_logarithmic_derivative","normalized_logarithmic_Mellin_moment",
           "logarithmic_Mellin_integral","beta_derivative"}
    with zipfile.ZipFile(folder/"15276339991.zip") as z:
        m=json.loads(read_member(z,"manifest.json"))
        assert m["working_bits"]==3600000 and m["fractional_digits"]==1000001
        assert m["rounding"]=="toward zero; identical floor of positive scaled interval"
        assert set(m["records"])==names
        for name,r in m["records"].items():
            data=read_member(z,name+".txt")
            assert hashlib.sha256(data).hexdigest()==r["sha256"]
            assert r["fractional_digits"]==1000001 and r["two_gamma_routes"] is True
            s=data.decode("ascii").strip()
            a,b=s.lstrip("-").split(".")
            assert a.isdecimal() and b.isdecimal() and len(b)==1000001
            assert s.startswith(r["preview"])
            print("AUTHENTICATED TRUNCATION PAYLOAD PASS",name,flush=True)
    # The authenticated original run proved the floor; this payload lacks bounds.
    return 7
def verify(folder):
    n=fixed(folder,14508409529,"m12-fixed-decimal-endpoints.jsonl.gz",[
        "eq:rabotnov-pi (174) F_E(pi^2)","eq:rabotnov-negpi (175) F_E(-pi^2)",
        "eq:rabotnov-ratio (176) sinh(pi/2)","eq:rabotnov-ratio (176) r_E(i pi)",
        "eq:rabotnov-eulerian (173) pi^2 specialization parameter",
        "eg:eq:15proved (273) critical coefficient in c-1/12",
        "eg:eq:restored-36 (274) vacuum limit","eg:eq:restored-37 (275) Q slope",
        "eg:eq:lambda-min (264) alternate phase candidate"])
    n+=fixed(folder,15097309262,"m12-quartic-fixed-endpoints.jsonl.gz",[
        "Fcrit(0) = 40^(1/4) Gamma(1/4)/(4 sqrt(pi))",
        "critical vacuum coefficient = 1/Fcrit(0)",
        "eq:cross-Qzero critical correlation coefficient"])
    n+=fixed(folder,15139623036,"m12-krein-fixed-endpoints.jsonl.gz",[
        "eq:ul-krein-angular parameter log(1+sqrt(2))","eq:ul-krein-angular parameter log(3)",
        "eq:ul-krein-angular norm sqrt(2)-1","eq:ul-krein-radius e^t1 = 1+sqrt(2)"])
    n+=table(folder)+stieltjes(folder)
    assert n==48
    print("48 ARCHIVED RECORDS VERIFIED; FULL SOURCE COVERAGE REMAINS SEPARATE",flush=True)
if __name__=="__main__":
    verify(Path(sys.argv[1]))
