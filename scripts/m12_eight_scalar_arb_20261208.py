"""M12 eight missing printed scalar certificates at 3,600,000 working bits.
The saddlepoint bracket is certified by strict signs; Newton only proposes
its centre. All fixed and significant rounding cells use exact rationals.
"""
import gzip, hashlib, json, sys
from pathlib import Path
import flint
from flint import arb, ctx, fmpz, fmpq

WORK, DIGITS, MIN = 3600000, 1000001, 3400000
assert flint.__version__ == "0.9.0"
sys.set_int_max_str_digits(0)

SPECS = [['endpoint','0.6366197723675813','nearest'],['joining_point','-0.6366197723675813','nearest'],['angle_degrees','35.3135743028257170','nearest'],['determinant','0.2580122754655959','nearest'],['beta_three','0.9689461462593694','nearest'],['bargmann_constant','1.0368450238583971902741679669','truncate'],['eta_quarter','-0.184391','nearest'],['polygamma_two_quarter','-129.3277399375369','nearest']]

def cumulants(s):
    E = s.exp()
    D = E-1
    assert s > 0 and D > 0
    return (arb(1)/s**2-E/D**2,
            -2/s**3+E*(E+1)/D**3,
            6/s**4-E*(E**2+4*E+1)/D**4)

def saddle_equation(s):
    return arb(1)/4+1/(s.exp()-1)-1/s

def eta_value():
    ctx.prec=128
    s=arb("3.593511969447426")
    # Each iteration proposes a midpoint, not an enclosure of the root.
    p=128
    while True:
        ctx.prec=p
        for _ in range(4):
            v,_,_=cumulants(s)
            assert v>0
            s=(s-saddle_equation(s)/v).mid()
        if p==WORK:
            break
        p=min(2*p,WORK)
    radius=arb(2)**(-(WORK-256))
    left=s-radius
    right=s+radius
    assert left>0 and left<right
    assert saddle_equation(left)<0 and saddle_equation(right)>0
    # Lambda' is strictly increasing on the positive real axis (M12 Lemma 5.3).
    # The two signs and continuity enclose the unique saddle.
    bracket=left.union(right)
    v,k3,k4=cumulants(bracket)
    assert v>0
    eta=(k4/v**2-5*k3**2/(3*v**3))/8
    return eta, {"lower":str(bracket.lower().fmpq()),
                 "upper":str(bracket.upper().fmpq()),
                 "left_sign":"negative","right_sign":"positive"}

def cell(lo,hi,d):
    scale=fmpz(10)**d
    a,b=2*lo.p*scale,2*hi.p*scale
    m=(a+lo.q)//(2*lo.q)
    assert a>(2*m-1)*lo.q and b<(2*m+1)*hi.q
    return m

def printed_check(lo,hi,printed,mode):
    d=len(printed.split(".")[1])
    m=fmpz(printed.replace(".",""))
    if mode=="nearest":
        assert cell(lo,hi,d)==m
    else:
        # Printed Bargmann constant has a trailing ellipsis, hence prefix.
        assert lo>0
        scale=fmpz(10)**d
        assert lo.p*scale>=m*lo.q and hi.p*scale<(m+1)*hi.q

def significant_cell(lo,hi):
    neg=hi<0
    if neg:
        lo,hi=-hi,-lo
    assert lo>0
    e=0
    while lo < fmpq(10)**e: e-=1
    while lo >= fmpq(10)**(e+1): e+=1
    assert hi<fmpq(10)**(e+1)
    m=cell(lo,hi,DIGITS-1-e)
    assert len(str(m))==DIGITS
    return ("-" if neg else "")+str(m),e

def sha(s):
    return hashlib.sha256(s.encode("ascii")).hexdigest()

def produce(folder):
    ctx.prec=WORK
    p=arb.pi()
    eta,root=eta_value()
    assert ctx.prec==WORK
    values=[2/p,-2/p,360*(1/p).atan()/p,8/p**3,p**3/32,
            (p/arb(1).exp()).sqrt().sqrt(),eta,-56*arb(3).zeta()-2*p**3]
    folder.mkdir(parents=True,exist_ok=True)
    output=folder/"m12-eight-scalar-endpoints.jsonl.gz"
    with gzip.open(output,"wt",compresslevel=1,encoding="ascii") as out:
        for (name,printed,mode),x in zip(SPECS,values):
            assert x.is_finite() and x.rel_accuracy_bits()>=MIN,(name,x.rel_accuracy_bits())
            lo,hi=x.lower().fmpq(),x.upper().fmpq()
            assert lo<=hi
            printed_check(lo,hi,printed,mode)
            m=str(cell(lo,hi,DIGITS))
            sig,exponent=significant_cell(lo,hi)
            row={"name":name,"printed":printed,"printed_mode":mode,
                 "working_bits":WORK,"relative_bits":x.rel_accuracy_bits(),
                 "fixed_decimal_places":DIGITS,"significant_digits":DIGITS,
                 "rounded_scaled_integer":m,"rounded_scaled_integer_sha256":sha(m),
                 "significant_integer":sig,"significant_exponent":exponent,
                 "significant_integer_sha256":sha(sig),
                 "lower_exact_dyadic":str(lo),"upper_exact_dyadic":str(hi)}
            if name=="eta_quarter":
                row["saddle_bracket"]=root
            out.write(json.dumps(row)+"\n")
            out.flush()
            print("FRESH ARB PASS",name,x.rel_accuracy_bits(),flush=True)
    return output

def verify(file):
    # Re-read the serialized dyadic endpoints and check both rounding
    # cells with exact rational arithmetic, independently of Arb balls.
    with gzip.open(file,"rt",encoding="ascii") as inp:
        rows=[json.loads(line) for line in inp]
    assert len(rows)==len(SPECS)==8
    for r,(name,printed,mode) in zip(rows,SPECS):
        assert r["name"]==name and r["printed"]==printed and r["printed_mode"]==mode
        assert r["working_bits"]==WORK and r["relative_bits"]>=MIN
        assert r["fixed_decimal_places"]==r["significant_digits"]==DIGITS
        lo,hi=fmpq(r["lower_exact_dyadic"]),fmpq(r["upper_exact_dyadic"])
        assert lo<=hi
        for den in (lo.q,hi.q):
            assert den>0 and (den & (den-1))==0
        printed_check(lo,hi,printed,mode)
        m=str(cell(lo,hi,DIGITS))
        sig,e=significant_cell(lo,hi)
        assert m==r["rounded_scaled_integer"] and sha(m)==r["rounded_scaled_integer_sha256"]
        assert sig==r["significant_integer"] and e==r["significant_exponent"]
        assert sha(sig)==r["significant_integer_sha256"]
        if name=="eta_quarter":
            ctx.prec=WORK
            br=r["saddle_bracket"]
            left=arb(fmpq(br["lower"]))
            right=arb(fmpq(br["upper"]))
            assert saddle_equation(left)<0 and saddle_equation(right)>0
        print("EIGHT SCALAR EXACT CELL PASS",name,flush=True)
    print("8 ADDITIONAL SCALAR CERTIFICATES VERIFIED",flush=True)

if __name__=="__main__":
    folder=Path(sys.argv[1])
    verify(produce(folder))
