"""Arb decimal-prefix certificates for M15 FERMAT_AGNESI, 2026-12-03.

This certifies numerical values of explicit closed forms, not their analytic
identification with lattice sums, geometric invariants or physical models.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import flint
from flint import arb, fmpz, ctx

TEX_SHA256 = "5a490ccc8540e56d781be28395a827948d4c033ff846e16e28dc2e1c7892a56a"
PDF_SHA256 = "2ef95bcd5dc9fecd3de0392ec2494bb8712650e633d112a5a2bcbf2b6ece6a16"
DIGITS = 1000001
PRECISIONS = (3600000, 3650000)

def evaluate():
    one = arb(1)
    p = arb.pi()
    s2, s3, s5 = arb(2).sqrt(), arb(3).sqrt(), arb(5).sqrt()
    log2 = arb(2).log()
    b4 = -4 * log2
    cm = (arb(5)/2).sqrt()
    rho = 5*s5/4
    kappa = 4/(5*s5)
    phi = (1+s5)/2
    f = 1/phi
    spin = 2*f/(1+f*f)
    gap = (1-f*f)/(1+f*f)
    outer = 1/(1+f*f)
    inner = f*f/(1+f*f)
    a3 = 2*(one/2).atan()
    sixth = arb(2).root(6)
    eta1 = log2
    eta0 = one/2
    l5 = 2*phi.log()/s5
    l8 = p/arb(8).sqrt()
    # Each tuple contains a formula and an alternate evaluation where useful.
    return {
        "unit_astroid_area": (3*p/8, 1+(3*p/8-1)),
        "sqrt432": (arb(432).sqrt(), 12*s3),
        "CM": (cm, s2/(2/s5), rho.root(3)*sixth, 1/(kappa.root(3)*(b4/24).exp()), 2/(2*(1+gap)*(1-gap)).sqrt()),
        "agnesi_curvature": (kappa, (one/2)/((one+one/4)*((one+one/4).sqrt())), 1/rho),
        "agnesi_radius": (rho, 1/kappa, cm**3/s2),
        "lens_area": (p-2, 4*(one.atan())-2),
        "residual_area_each": (3*p/8-1, ((p-2)-p/4)/2),
        "alpha3_radians": (a3, (arb(3)/5).acos()),
        "alpha3_degrees": (180*a3/p,),
        "cos_alpha3": (arb(3)/5, a3.cos()),
        "sin_alpha3": (arb(4)/5, a3.sin()),
        "Madelung_b4_2_closed_form": (b4, -8*eta1*eta0),
        "two_sixth_root": (sixth, (-b4/24).exp(), s2.root(3)),
        "madelung_exp_positive": ((b4/24).exp(), 1/sixth),
        "eta_1": (eta1,),
        "eta_0": (eta0,),
        "displacement_imaginary_part": (p*cm, p*rho.root(3)/(b4/24).exp(), s2*p*phi.log()/l5),
        "half_displacement_imaginary_part": (p*cm/2, 2*l8/(2/s5)),
        "threshold_length_ratio": (1/cm, (arb(2)/5).sqrt()),
        "inflection_positive": (1/s3,),
        "agnesi_P_x": (1/s2,),
        "agnesi_Q_x": (s2,),
        "golden_ratio": (phi,),
        "kerr_golden_F": (f, (s5-1)/2),
        "kerr_golden_spin": (spin, 2/s5),
        "kerr_golden_gap": (gap, 1/s5),
        "kerr_golden_outer_fraction": (outer, (1+gap)/2),
        "kerr_golden_inner_fraction": (inner, (1-gap)/2),
        "kerr_golden_irreducible_mass_ratio": (outer.sqrt(), ((1+gap)/2).sqrt()),
        "kerr_golden_rotational_mass_ratio": (inner.sqrt(), ((1-gap)/2).sqrt()),
        "L5_1_closed_form": (l5,),
        "L8_1_closed_form": (l8,),
    }

def prefix(x, digits, scale):
    if not x.is_finite():
        raise ArithmeticError("nonfinite ball")
    if x < 0:
        sign, mag = "-", -x
    elif x > 0:
        sign, mag = "", x
    elif x.is_exact() and x == 0:
        sign, mag = "", x
    else:
        raise ArithmeticError("unresolved sign")
    y = mag * arb(scale)
    lo, hi = y.lower().floor(), y.upper().floor()
    if not (lo.is_exact() and hi.is_exact()):
        raise ArithmeticError("inexact endpoint floors")
    a, b = lo.unique_fmpz(), hi.unique_fmpz()
    if a is None or b is None or a != b:
        raise ArithmeticError("decimal cell not unique")
    remainder = y-arb(a)
    if not (remainder >= 0 and remainder < 1):
        # Exact decimals can lie on a cell boundary. In that case the exact
        # endpoint-floor test above is the authoritative certificate.
        if not (y.lower() >= arb(a) and y.upper() < arb(a+1)):
            raise ArithmeticError("decimal-cell containment failed")
    raw = a.str().zfill(digits+1)
    return sign+raw[:-digits]+"."+raw[-digits:], remainder.str(40, radius=True)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    digits = 50 if args.smoke else DIGITS
    precisions = (512, 768) if args.smoke else PRECISIONS
    out = args.output
    out.mkdir(parents=True, exist_ok=True)
    scale = fmpz(10)**digits
    # For rational nonterminating values and irrational values, endpoint
    # floors give the truncated signed decimal expansion, not rounding.
    # The exact rational values 3/5,4/5,1/2 are dyadic/non-dyadic
    # terminating decimals. Certify these separately by exact fmpz arithmetic.
    exact = {"cos_alpha3": (3,5), "sin_alpha3": (4,5), "eta_0": (1,2)}
    records = {}
    for bits in precisions:
        ctx.prec = bits
        values = evaluate()
        for name, forms in values.items():
            if name in exact:
                n,d = exact[name]
                k = (scale*n)//d
                assert k*d == scale*n
                raw = k.str().zfill(digits+1)
                val = raw[:-digits]+"."+raw[-digits:]
                # Arb evaluations must enclose the exact rational; compare
                # with a rational enclosure via overlap, not the floor at
                # a decimal boundary.
                target = arb(n)/d
                for x in forms:
                    if not x.overlaps(target):
                        raise ArithmeticError(name+" rational check")
                checks = ["exact rational cell"]
            else:
                results = [prefix(x,digits,scale) for x in forms]
                val = results[0][0]
                if any(v != val for v,_ in results):
                    raise ArithmeticError(name+" alternate expressions disagree")
                checks = [r for _,r in results]
            data = (val+"\n").encode("ascii")
            digest = hashlib.sha256(data).hexdigest()
            if name in records:
                if records[name]["sha256"] != digest:
                    raise ArithmeticError(name+" precision runs disagree")
            else:
                (out/(name+".txt")).write_bytes(data)
                records[name] = {"sha256": digest, "fractional_digits": digits, "evaluations": []}
            records[name]["evaluations"].append({"bits":bits, "scaled_cell_remainder_balls":checks})
            print(name,bits,digest,flush=True)
    report = {
        "source_archive":"Manuscript_15_20261203_FERMAT_AGNESI(1).zip",
        "tex_sha256":TEX_SHA256,"pdf_sha256":PDF_SHA256,
        "git_head":subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip(),
        "python_flint":flint.__version__, "bits":precisions,
        "fractional_digits":digits,"mode":"smoke" if args.smoke else "full",
        "method":"signed truncation, exact endpoint floors; exact terminating rationals separately",
        "scope":"closed-form numerical values only; no proof of analytic or physical identification",
        "records":records
    }
    assert len(records)==32
    (out/"certificate.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Certified",len(records),"values at",digits,"fractional digits",flush=True)
if __name__=="__main__":
    main()
