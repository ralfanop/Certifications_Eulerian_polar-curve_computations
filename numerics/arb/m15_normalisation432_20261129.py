"""Independent rigorous Arb enclosures for the M15 EQ263 revision.
All decimal rounding is checked against exact dyadic endpoints.
The enveloping inequalities (288)-(289) remain conjectural.
"""
import gzip, hashlib, json, sys
from pathlib import Path
from fractions import Fraction as Q
from flint import arb, ctx, fmpz

sys.set_int_max_str_digits(0)
WORK, DIGITS = 3600000, 1000001
ctx.prec = WORK
out = Path("m15-432-arb")
out.mkdir(exist_ok=True)
scale = fmpz(10)**DIGITS
pi = arb.pi()
X = arb(432)/pi
oldOdd, oldEven = (arb(216)/pi).sqrt(), (arb(864)/pi).sqrt()
odd, even = (arb(432)/(2*pi)).sqrt(), (arb(432)*(2/pi)).sqrt()
cyc = pi.reciprocal()*2 if hasattr(pi, "reciprocal") else 2/pi
values = []
def check(name, a, b):
    assert a.overlaps(b), name
    values.append((name,a,b))
    print("OVERLAP",name,flush=True)

check("odd_limit",odd,oldOdd)
check("even_limit",even,oldEven)
check("eq263_ratio",even/odd,arb(2))
check("cycloidal_ratio",cyc,(pi/2).sin()/(pi/2))
check("odd_cycloidal",odd,(arb(432)/4*cyc).sqrt())
check("even_cycloidal",even,(arb(432)*cyc).sqrt())
check("odd_angular_limit",2*oldOdd,(432*cyc).sqrt())
check("even_angular_limit",2*oldEven,(4*432*cyc).sqrt())
for n in (4,5,1000):
    check(f"odd_prefactor_N{n}",(arb(432)/(2*pi*n)).sqrt(),(arb(216)/(pi*n)).sqrt())
    check(f"even_prefactor_N{n}",(arb(432)/n*(2/pi)).sqrt(),(arb(864)/(pi*n)).sqrt())
    check(f"odd_gaussian_N{n}",(arb(432)*n*n/(2*pi*(n+2)**3)).sqrt(),(arb(216)*n*n/(pi*(n+2)**3)).sqrt())
    check(f"even_gaussian_N{n}",(arb(432)*(2/pi)*n*n/(n+2)**3).sqrt(),(arb(864)*n*n/(pi*(n+2)**3)).sqrt())
    check(f"odd_inverse_N{n}",(2*pi*n/432).sqrt(),(pi*n/216).sqrt())
    check(f"even_inverse_N{n}",(pi*n/(432*2)).sqrt(),(pi*n/864).sqrt())

# Polynomial arrays in ascending degree, first in 1/pi, second in 432/pi.
rows=[
("A1",["-15/4","-72"],["-15/4","-1/6"]),
("B1",["-33/4","-288"],["-33/4","-2/3"]),
("A2",["1829/160","810","46656/5"],["1829/160","15/8","1/20"]),
("B2",["7589/160","7128","746496/5"],["7589/160","33/2","4/5"]),
("even2",["26","10008","248832"],["26","139/6","4/3"]),
("odd2",["60","11160","248832"],["60","155/6","4/3"]),
("even3",["-80","-624798/5","-48356352/5","-797257728/5"],["-80","-34711/120","-2332/45","-89/45"]),
("odd3",["-1656/5","-830358/5","-10533888","-797257728/5"],["-1656/5","-15377/40","-508/9","-89/45"]),
("even4",["242","28695357/25","1001424384/5","306718783488/35","3812432707584/35"],["242","1062791/400","5366/5","205439/1890","5911/1890"]),
("odd4",["43776/25","47251377/25","1233709056/5","66215688192/7","3812432707584/35"],["43776/25","1750051/400","19832/15","44351/378","5911/1890"]),
]
def evaluate(coeff,x):
    a=arb(0)
    for q in reversed(coeff):
        a=a*x+arb(q.numerator)/q.denominator
    return a
terms=0
for name,old,new in rows:
    old,new=list(map(Q,old)),list(map(Q,new))
    for k,(a,b) in enumerate(zip(old,new)):
        assert a==b*432**k,(name,k,a,b)
        terms+=1
    check(name,evaluate(new,X),evaluate(old,1/pi))
print("EXACT RATIONAL COEFFICIENTS",terms,flush=True)

def round_exact(x):
    assert x.is_finite() and x.rel_accuracy_bits()>=3400000
    lo,hi=x.lower().fmpq(),x.upper().fmpq()
    a,b=2*lo.p*scale,2*hi.p*scale
    m=(a+lo.q)//(2*lo.q)
    assert lo<=hi and a>(2*m-1)*lo.q and b<(2*m+1)*hi.q
    return str(m),str(lo),str(hi)
records=[]
with gzip.open(out/"exact-endpoints.jsonl.gz","wt",compresslevel=1) as f:
    for name,a,b in values:
        ma,la,ha=round_exact(a)
        mb,lb,hb=round_exact(b)
        assert ma==mb,name
        rec={"name":name,"working_bits":WORK,"digits":DIGITS,
             "min_relative_bits":min(a.rel_accuracy_bits(),b.rel_accuracy_bits()),
             "rounded_sha256":hashlib.sha256(ma.encode()).hexdigest()}
        f.write(json.dumps(dict(rec,rounded_scaled_integer=ma,new_lower=la,new_upper=ha,old_lower=lb,old_upper=hb))+"\n")
        records.append(rec)
        print(name,"PASS",rec["min_relative_bits"],"bits",flush=True)
(out/"summary.json").write_text(json.dumps({"edition":"Manuscript_15_20261129_EQ263","working_bits":WORK,"exact_rational_terms":terms,"results":records},indent=2))
print("M15 432 ARB SUCCESS",len(records),"minimum relative bits",min(r["min_relative_bits"] for r in records),flush=True)
