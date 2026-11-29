"""M15 §7.11, MODULAR_RABOTNOV author archive.
Exact dyadic endpoints and strict million-fractional-decimal rounding.
Numerical checks do not prove identities of functions or the physical model.
"""
import gzip, hashlib, json, sys, time
from pathlib import Path
from flint import arb, ctx, fmpz
sys.set_int_max_str_digits(0)
WORK, DIGITS = 3600000, 1000001
ctx.prec = WORK
out = Path("m15-modular-rabotnov-arb")
out.mkdir(exist_ok=True)
scale = fmpz(10)**DIGITS
pi = arb.pi()
r2, r5, r8 = arb(2).sqrt(), arb(5).sqrt(), arb(8).sqrt()
u = 1/r8
r0 = u.sinh()/u
r1 = (2*u).sinh()/(2*u)
Fhalf = r0/2
Ftwo = 2*r1
angle = 2*(arb(1)/2).atan()
angle_tan = (arb(4)/3).atan()
angle_cos = (arb(3)/5).acos()
ratio = u.cosh()
gold = (1+r5)/2
loggold = gold.log()
Lfive = 2*loggold/r5
ell_im = pi*(arb(5)/2).sqrt()
major = (2*arb(1).sinh()+3*arb(1).cosh())/4-1
def check_overlap(name, x, y):
    assert x.overlaps(y), name
    print("OVERLAP", name, flush=True)
check_overlap("angle arctan", angle, angle_tan)
check_overlap("angle arccos", angle, angle_cos)
check_overlap("phase cosine", angle.cos(), arb(3)/5)
check_overlap("phase sine", angle.sin(), arb(4)/5)
check_overlap("F_E(1/2) direct", Fhalf, 2*(arb(1)/2).sqrt()*u.sinh())
check_overlap("F_E(2) direct", Ftwo, 2*r2*(r2/2).sinh())
check_overlap("Rabotnov ratio", Ftwo/(4*Fhalf), ratio)
check_overlap("Eulerian ratio", r1/r0, ratio)
check_overlap("imaginary displacement L", ell_im, r2*pi*loggold/Lfive)
check_overlap("5/8 coefficient", (ell_im/(2*pi))**2, arb(5)/8)
check_overlap("arithmetic coefficient", (loggold/Lfive)**2/2, arb(5)/8)
check_overlap("cosine from L", 1-(Lfive/loggold)**2/2, arb(3)/5)
assert major < arb(160)/213 < 1
assert arb(1)/2 < arb(5)/8
values = [
 ("alpha3_radians",angle),("alpha3_degrees",180*angle/pi),
 ("complement_degrees",90-180*angle/pi),("phase_re",arb(3)/5),("phase_im",arb(4)/5),
 ("r_E_z0",r0),("r_E_z1",r1),("F_E_half",Fhalf),("F_E_two",Ftwo),
 ("ratio_cosh_inv_sqrt8",ratio),("golden_ratio",gold),("log_golden",loggold),
 ("Lfive_one_closed_form",Lfive),("ell_imaginary",ell_im),
 ("full_ell_normalised_square",-arb(5)/2),("lerch_coefficient",arb(5)/8),
 ("lerch_improved",arb(1)/2),("factorial_ratio",arb(9)/80),
 ("factorial_sum",major),("factorial_majorant",arb(160)/213),
 ("margin",1-arb(160)/213),
]
# Independent lower precision L-series evaluation via digamma residues.
# The digamma difference follows from the convergent residue-block series.
with ctx.workprec(2000):
    a,b,c,d = [arb(k)/5 for k in (1,2,3,4)]
    ld = (b.digamma()+c.digamma()-a.digamma()-d.digamma())/5
    check_overlap("independent L(1,chi5) digamma 2000 bits", Lfive, ld)
    assert ld.rel_accuracy_bits() >= 1950
    print("Lfive independent relative bits",ld.rel_accuracy_bits(),flush=True)
records=[]
with gzip.open(out/"exact-endpoints.jsonl.gz","wt",compresslevel=1) as f:
    for name,x in values:
        bits=x.rel_accuracy_bits()
        assert x.is_finite() and bits>=3400000,(name,bits)
        lo,hi=x.lower().fmpq(),x.upper().fmpq()
        a,b=2*lo.p*scale,2*hi.p*scale
        m=(a+lo.q)//(2*lo.q)
        assert lo<=hi and a>(2*m-1)*lo.q and b<(2*m+1)*hi.q,name
        ms=str(m)
        item={"name":name,"working_bits":WORK,"relative_accuracy_bits":bits,
              "fixed_decimal_places":DIGITS,"rounded_scaled_integer":ms,
              "rounded_scaled_integer_sha256":hashlib.sha256(ms.encode()).hexdigest(),
              "lower_exact_dyadic":str(lo),"upper_exact_dyadic":str(hi)}
        f.write(json.dumps(item)+"\n")
        records.append({k:v for k,v in item.items() if k not in ("rounded_scaled_integer","lower_exact_dyadic","upper_exact_dyadic")})
        print(name,"PASS",bits,"bits,",DIGITS,"fixed decimal places",flush=True)
(out/"summary.json").write_text(json.dumps({"source_sha256":"f391e87298c5f2b84469432600e34f07aa92da69efdbc4a7f253d929122df8c8","working_bits":WORK,"results":records},indent=2))
print("M15 ARB SUCCESS",len(records),"minimum relative bits",min(x["relative_accuracy_bits"] for x in records),flush=True)
