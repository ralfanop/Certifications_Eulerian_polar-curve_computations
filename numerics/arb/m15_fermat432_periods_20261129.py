"""M15 12.1: independent beta and Gamma evaluation of Fermat periods.
Compare exact dyadic endpoints, not decimal strings from Arb formatting.
The central L-value is evaluated from its classical Gamma formula;
this is not an independent proof of modularity or of an analytic L-series.
"""
import gzip, hashlib, json, sys
from pathlib import Path
from flint import arb, ctx, fmpz, fmpq
sys.set_int_max_str_digits(0)
BITS,DIGITS=3600000,1000001
ctx.prec=BITS
out=Path("m15-fermat432-arb")
out.mkdir(exist_ok=True)
scale=fmpz(10)**DIGITS
pi=arb.pi()
third=arb(1)/3
sixth=arb(1)/6
half=arb(1)/2
two_thirds=arb(2)/3
args={"g1":fmpq(1,3),"g2":fmpq(2,3),"g6":fmpq(1,6),"gh":fmpq(1,2),"g56":fmpq(5,6)}
def exact_rational_gamma(name):
    # Pass the exact rational to FLINT, not an approximate real ball.
    # The rational-specific kernel avoids the general Stirling path.
    print("Gamma exact rational",name,str(args[name]),"at",BITS,"bits",flush=True)
    x=arb.gamma_fmpq(args[name])
    assert x.is_finite() and x.rel_accuracy_bits()>=3400000
    print("Gamma enclosure computed",name,x.rel_accuracy_bits(),flush=True)
    return x
if len(sys.argv)==3 and sys.argv[1]=="gamma":
    name=sys.argv[2]
    x=exact_rational_gamma(name)
    assert x.is_finite() and x.rel_accuracy_bits()>=3400000
    (out/(name+".json")).write_text(json.dumps({"name":name,"bits":BITS,
        "lo":str(x.lower().fmpq()),"hi":str(x.upper().fmpq())}))
    print(name,"Gamma PASS",x.rel_accuracy_bits(),flush=True)
    sys.exit(0)
def gamma_value(name):
    if sys.argv[1:]==["assemble"]:
        r=json.loads((out/(name+".json")).read_text())
        assert r["name"]==name and r["bits"]==BITS
        lo,hi=fmpq(r["lo"]),fmpq(r["hi"])
        assert 0<lo<=hi
        x=arb((lo+hi)/2,(hi-lo)/2)
        assert x.lower().fmpq()<=lo and x.upper().fmpq()>=hi
        return x
    return exact_rational_gamma(name)
g1,g2,g6,gh,g56=(gamma_value(n) for n in args)
print("Gamma evaluations complete",flush=True)
S=g1**3/(2*pi)
F=S/arb(12).sqrt()
F_beta=g6*gh/(3*arb(432).root(6)*g2)
I=g1**2/(3*g2)
I_gamma=g1**3/(2*pi*arb(3).sqrt())
T_beta=(g1*gh/g56+g1*g6/gh)/(3*arb(16).root(6))
Codd=(arb(432)/(2*pi)).sqrt()
Ceven=(arb(432)*(2/pi)).sqrt()
v=arb(1)/12
L=arb(3).sqrt()*g1**3/(18*pi)
pairs=[
("odd_coefficient",Codd,(1/(8*pi*v**3)).sqrt()),
("even_coefficient",Ceven,((2/pi)/(4*v**3)).sqrt()),
("parity_ratio",Ceven/Codd,arb(2)),
("variance_coefficient",1/(4*v**3),arb(432)),
("g3",1/v**3,arb(1728)),
("stephens_period",S,arb(12).sqrt()*F_beta),
("fermat_period",F,F_beta),
("fermat_arc",I,I_gamma),
("minimal_period",2*F,I),
("abelian_third_period",I/6,F_beta/3),
("isogenous_real_period",3*F,T_beta),
("period_compensation",Ceven*F_beta**3,S**3*(2/pi).sqrt()/2),
("central_L_gamma",L,I/3),
("gamma_reflection",g1*g2,2*pi/arb(3).sqrt()),
("gaussian_cycloidal",((2/pi).sqrt())**2,(pi/2).sin()/(pi/2)),
]
def rounding(x):
    assert x.is_finite() and x.rel_accuracy_bits()>=3400000
    lo,hi=x.lower().fmpq(),x.upper().fmpq()
    a,b=2*lo.p*scale,2*hi.p*scale
    m=(a+lo.q)//(2*lo.q)
    assert lo<=hi and a>(2*m-1)*lo.q and b<(2*m+1)*hi.q
    return str(m),str(lo),str(hi)
records=[]
with gzip.open(out/"exact-endpoints.jsonl.gz","wt",compresslevel=1) as f:
    for name,a,b in pairs:
        assert a.overlaps(b),name
        ma,la,ha=rounding(a)
        mb,lb,hb=rounding(b)
        assert ma==mb,name
        rec={"name":name,"working_bits":BITS,"digits":DIGITS,
            "min_relative_bits":min(a.rel_accuracy_bits(),b.rel_accuracy_bits()),
            "rounded_sha256":hashlib.sha256(ma.encode()).hexdigest()}
        f.write(json.dumps(dict(rec,rounded_scaled_integer=ma,first_lower=la,first_upper=ha,second_lower=lb,second_upper=hb))+"\n")
        records.append(rec)
        print(name,"PASS",rec["min_relative_bits"],flush=True)
(out/"summary.json").write_text(json.dumps({"section":"12.1","working_bits":BITS,"results":records},indent=2))
print("M15 FERMAT432 ARB SUCCESS",len(records),"minimum relative bits",min(r["min_relative_bits"] for r in records),flush=True)
