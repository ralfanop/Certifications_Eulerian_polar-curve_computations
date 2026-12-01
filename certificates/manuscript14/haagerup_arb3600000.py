"""M14 2026-11-30 Haagerup revision: certified balls, not bounds on K_G itself.
Elliptic functions in FLINT take the parameter m=k^2, not the modulus k.
A Newton iterate is only a proposal; strict endpoint signs certify the root
using the uniqueness theorem in Haagerup and the manuscript.
"""
import argparse, gzip, json, sys
from flint import arb, acb, ctx, fmpz, __version__
p=argparse.ArgumentParser()
p.add_argument("--case", choices=["gamma","root","eulerian"], required=True)
p.add_argument("--bits", type=int, default=3600000)
p.add_argument("--digits", type=int, default=1000001)
a=p.parse_args()
assert __version__=="0.9.0"
if hasattr(sys,"set_int_max_str_digits"): sys.set_int_max_str_digits(0)
ctx.prec=a.bits
def elliptics(m):
    K=acb(m).elliptic_k()
    E=acb(m).elliptic_e()
    assert K.imag.contains(0) and E.imag.contains(0)
    return K.real,E.real
def phi_over_k(m):
    K,E=elliptics(m)
    return (E-(1-m)*K)/m
def fdf(k):
    K,E=elliptics(k*k)
    v=(E-(1-k*k)*K)/k
    return v-arb.pi()*(1+k)/8, K-v/k-arb.pi()/8
def f(k):
    return fdf(k)[0]
values={}
extra={}
if a.case=="gamma":
    pi=arb.pi()
    g=(arb(1)/4).gamma()
    K=g*g/(4*(2*pi).sqrt())
    L=K-pi/(4*K)
    assert L>0
    cand=1/L
    cand2=4*(2*pi).sqrt()*g*g/(g**4-8*pi*pi)
    assert (cand-cand2).contains(0)
    # Independent elliptic evaluation at m=-1.
    Ki,Ei=elliptics(arb(-1))
    Li=2*Ki-Ei
    assert (K-Ki).contains(0) and (L-Li).contains(0)
    values={"gamma_quarter":g,"K_i":K,"abs_phi_i":L,"Haagerup_candidate":cand,
            "candidate_independent_elliptic":1/Li}
elif a.case=="eulerian":
    m=-arb(1)/2
    K,E=elliptics(m)
    h=phi_over_k(m)
    # Im phi(i/sqrt(2)), and normalized Stieltjes kernel at s=1/2.
    values={"K_i_over_sqrt2":K,"E_i_over_sqrt2":E,
            "abs_phi_i_over_sqrt2":h/arb(2).sqrt(),
            "normalized_kernel_half":4*h/arb.pi()}
else:
    # Doubling precision, plus a final full-precision correction. All midpoint
    # operations are proposals; no claim is based on Newton convergence alone.
    ctx.prec=128
    k=arb("0.81256")
    for _ in range(6):
        v,d=fdf(k)
        assert d>0
        k=(k-v/d).mid()
    b=128
    while b<a.bits:
        b=min(a.bits,2*b-16)
        ctx.prec=b
        v,d=fdf(k)
        assert d>0
        k=(k-v/d).mid()
    for _ in range(2):
        v,d=fdf(k)
        assert d>0
        k=(k-v/d).mid()
    eps=arb(2)**(-a.bits+128)
    lo=(k-eps).lower()
    hi=(k+eps).upper()
    assert 0<lo and hi<1
    assert f(lo)<0 and f(hi)>0, "root endpoint signs not certified"
    root=lo.union(hi)
    assert root.contains(k)
    values={"Haagerup_root":root,
            "historical_Haagerup_upper_bound":8/(arb.pi()*(1+root))}
    extra={"root_lower_exact":str(lo.fmpq()),"root_upper_exact":str(hi.fmpq()),
           "strict_endpoint_signs":True}
    print("ROOT STRICT ENDPOINT SIGNS PASS",flush=True)
scale=fmpz(10)**a.digits
def record(name,v):
    assert v.is_finite() and v>0,name
    bits=v.rel_accuracy_bits()
    assert bits>=a.bits-1000,(name,bits)
    lo,hi=v.lower().fmpq(),v.upper().fmpq()
    aa,bb=2*lo.p*scale,2*hi.p*scale
    m=(aa+lo.q)//(2*lo.q)
    assert aa>(2*m-1)*lo.q and bb<(2*m+1)*hi.q,(name,"rounding cell")
    digits=str(m).zfill(a.digits+1)
    rounded=digits[:-a.digits]+"."+digits[-a.digits:]
    print(name,"prefix",rounded[:28],"relative_bits",bits,"fractional_digits",a.digits,"PASS",flush=True)
    return {"name":name,"relative_bits":bits,"fractional_digits":a.digits,
            "rounded":rounded,"lower_exact":str(lo),"upper_exact":str(hi)}
with gzip.open("m14-haagerup-"+a.case+".json.gz","wt",compresslevel=1) as out:
    json.dump({"case":a.case,"working_bits":a.bits,"python_flint":__version__,
               "scope":"analytic scalar quantities, not optimal Grothendieck constant",
               **extra,"records":[record(n,v) for n,v in values.items()]},out)
