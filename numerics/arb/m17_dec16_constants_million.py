#!/usr/bin/env python3
"""Exact rounding certificates for closed-form constants of M17, 16 Dec 2026.
Source Cyclohedral.tex SHA256 d837ee012fe1d4860be374acbe6cc5d5e555af3d708ecfc0159352ce778539bb.
Does not duplicate L8 and Cassini area certificates (#704, #1010).
"""
import hashlib
import json
import sys
from pathlib import Path
import flint
from flint import arb, ctx, fmpz

assert flint.__version__ == "0.9.0"
sys.set_int_max_str_digits(0)
PLACES = 1000001
WORK_BITS = 3600000
ctx.prec = WORK_BITS
scale = fmpz(10) ** PLACES

def rounded_cell(lo, hi, factor):
    a, ra = divmod(2 * lo.p * factor + lo.q, 2 * lo.q)
    b, rb = divmod(2 * hi.p * factor + hi.q, 2 * hi.q)
    assert a == b and ra > 0 and rb > 0
    return a

def certify(name, x, formula, prefix=None):
    assert x.is_finite() and x > 0
    acc = x.rel_accuracy_bits()
    assert acc >= 3500000
    lo, hi = x.lower().fmpq(), x.upper().fmpq()
    assert 0 < lo <= hi
    m = rounded_cell(lo, hi, scale)
    digits = str(m // scale) + "." + str(m % scale).zfill(PLACES)
    assert len(digits.split(".")[1]) == PLACES
    if prefix is not None:
        n = len(prefix.split(".")[1])
        assert rounded_cell(lo, hi, fmpz(10)**n) == fmpz(prefix.replace(".", ""))
    digest = hashlib.sha256(digits.encode("ascii")).hexdigest()
    Path("certificates", name + ".txt").write_text(digits, encoding="ascii")
    print("PASS", name, "relative_bits", acc, "sha256", digest, flush=True)
    return dict(name=name, formula=formula, relative_accuracy_bits=acc,
                decimal_places=PLACES, rounded_sha256=digest,
                lower_endpoint_exact=str(lo), upper_endpoint_exact=str(hi),
                strict_cell=True, manuscript_decimal=prefix)

def main():
    Path("certificates").mkdir(exist_ok=True)
    p = arb.pi()
    q = arb(2).sqrt()
    eta = q - 1
    values = [
        ("zonal_ratio_eq252", 2*(p*p/3-3).sqrt(), "2 sqrt(pi^2/3-3)", "1.07678806400601018724669166225892582825273054853"),
        ("trace_collision", 2/arb(5).sqrt(), "2/sqrt(5)", None),
        ("trace_j1728", arb(8).sqrt(), "sqrt(8)", None),
        ("trace_j8000_first", 2*(1+q), "2(1+sqrt(2))", None),
        ("trace_j8000_second", (2*(1+q)).sqrt(), "sqrt(2(1+sqrt(2)))", None),
        ("product_norm", 1+q, "1+sqrt(2)", None),
        ("transvection_norm", (1+q).sqrt(), "sqrt(1+sqrt(2))", None),
        ("kennedy_eta4", eta, "sqrt(2)-1", None),
        ("legendre_first", eta**2, "(sqrt(2)-1)^2", None),
        ("legendre_second", 2*eta, "2(sqrt(2)-1)", None),
        ("other_packing_ratio", (3-2*q)/2, "(3-2sqrt(2))/2", None),
        ("kennedy_eta9", 5-2*arb(6).sqrt(), "5-2sqrt(6)", None),
        ("packing_density_factor", 1-1/q, "1-1/sqrt(2)", None),
        ("packing_density", p*(1-1/q), "pi(1-1/sqrt(2))", None),
        ("table1_sqrt_2_pi", (2/p).sqrt(), "sqrt(2/pi)", None),
        ("table1_4_pi2", 4/p**2, "4/pi^2", None),
        ("table1_sqrt_pi_2", (p/2).sqrt(), "sqrt(pi/2)", None),
        ("table1_pi_2", p/2, "pi/2", None),
        ("table1_pi3_8", p**3/8, "pi^3/8", None),
        ("cassini_period", 2*p, "2pi", None),
    ]
    results = [certify(*v) for v in values]
    Path("certificates/manifest.json").write_text(json.dumps(dict(
        status="CERTIFIED", manuscript_sha256="d837ee012fe1d4860be374acbe6cc5d5e555af3d708ecfc0159352ce778539bb",
        backend=flint.__version__, working_bits=WORK_BITS,
        values=results), indent=2), encoding="utf-8")
    print("SUCCESS M17 DEC16 CLOSED FORMS", len(results), flush=True)

if __name__ == "__main__":
    main()
