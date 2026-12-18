#!/usr/bin/env python3
"""M15 (1698): strict Arb fixed-place certificates of the arithmetic values.

Source: 15.tex, SHA256 b2390f9924798802953479dedfc27513e24ac4cfe2dcccd045ee94a5d6cfa4dc
The analytic class number formula and the marked-lift distance theorem are
not certified by this numerical program. Rounding is to 1,000,001 places
AFTER the decimal point, not 1,000,001 significant figures.
"""
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path
import flint
from flint import arb, ctx, fmpz

PLACES = 1_000_001
WORK = 3_600_000
MIN = 3_400_000
assert flint.__version__ == "0.9.0"
ctx.prec = WORK
Q = fmpz(10) ** PLACES

def chi(n):
    if gcd(n, 56) != 1:
        return 0
    c8 = 1 if n % 8 in (1, 7) else -1
    c7 = 1 if pow(n % 7, 3, 7) == 1 else -1
    return c8 * c7

def certify(name, x, out):
    assert x.is_finite() and x > 0, name
    bits = x.rel_accuracy_bits()
    assert bits >= MIN, (name, bits)
    lo, hi = x.lower().fmpq(), x.upper().fmpq()
    assert 0 < lo <= hi
    # Exact dyadic endpoints; the entire ball must be in one open rounding cell.
    a, b = 2 * lo.p * Q, 2 * hi.p * Q
    n = (a + lo.q) // (2 * lo.q)
    assert a > (2 * n - 1) * lo.q, (name, "lower")
    assert b < (2 * n + 1) * hi.q, (name, "upper")
    fixed = str(n // Q) + "." + str(n % Q).zfill(PLACES)
    assert len(fixed.split(".")[1]) == PLACES
    # Also certify the literal first PLACES digits, without rounding.
    t = (lo.p * Q) // lo.q
    assert lo.p * Q >= t * lo.q
    assert hi.p * Q < (t + 1) * hi.q, (name, "truncation")
    truncated = str(t // Q) + "." + str(t % Q).zfill(PLACES)
    assert len(truncated.split(".")[1]) == PLACES
    result = {
        "name": name, "decimal_places_after_point": PLACES,
        "relative_bits": bits, "rounded_decimal": fixed,
        "truncated_decimal": truncated,
        "rounded_sha256": hashlib.sha256(fixed.encode("ascii")).hexdigest(),
        "truncated_sha256": hashlib.sha256(truncated.encode("ascii")).hexdigest(),
        "strict_full_interval_in_rounding_cell": True,
        "full_interval_in_truncation_cell": True,
        "arb_ball": x.str(1100000, radius=True, more=True),
    }
    out.write(json.dumps(result) + "\n")
    print(name, bits, "fixed-place rounding and truncation PASS", flush=True)
    return {"name": name, "relative_bits": bits,
            "rounded_sha256": result["rounded_sha256"],
            "truncated_sha256": result["truncated_sha256"]}

def main():
    moment = sum(n * chi(n) for n in range(56))
    assert moment == -224
    assert sum(chi(n) for n in range(56)) == 0
    assert sum(n*n*chi(n) for n in range(56)) == -12544
    assert all(chi(56-n) == -chi(n) for n in range(57))
    forms = [(a,b,c) for a in range(1,5) for b in range(-a+1,a+1)
             for c in range(a,57) if b*b-4*a*c == -56
             and (a != c or b >= 0)]
    assert forms == [(1,0,14),(2,0,7),(3,-2,5),(3,2,5)]
    assert all(gcd(gcd(a,b),c)==1 for a,b,c in forms)
    pi = arb.pi()
    r14, r56 = arb(14).sqrt(), arb(56).sqrt()
    d = pi * r14
    residue = 2 * pi * len(forms) / (2 * r56)
    L = -pi * moment / (56 * r56)
    d_L, d_res = 7 * L, 7 * residue
    assert d.overlaps(d_L) and d.overlaps(d_res)
    values = {
        "sqrt14": r14,
        "sqrt56": r56,
        "d_spin_pi_sqrt14": d,
        "L56_1_odd_character_formula": L,
        "zeta_K_residue_class_number_formula": residue,
        "seven_L56_1": d_L,
        "seven_zeta_K_residue": d_res,
        "vertical_distance_gap": 4*pi-d,
        "D6_minimum_flux_coefficient": 2*arb(66).sqrt(),
        "D6_minimum_fixed_flux_action_sqrt_factor": (arb(33)/2).sqrt(),
    }
    with gzip.open("m15-dedekind-fixed-million.jsonl.gz","wt",compresslevel=1) as out:
        records = [certify(k,v,out) for k,v in values.items()]
    byname = {r["name"]:r for r in records}
    for field in ("rounded_sha256","truncated_sha256"):
        assert len({byname[k][field] for k in
            ("d_spin_pi_sqrt14","seven_L56_1","seven_zeta_K_residue")}) == 1
        assert byname["L56_1_odd_character_formula"][field] == byname["zeta_K_residue_class_number_formula"][field]
    Path("m15-dedekind-fixed-million.json").write_text(json.dumps({
        "status":"CERTIFIED", "python_flint":flint.__version__,
        "working_bits":WORK, "required_relative_bits":MIN,
        "decimal_places_after_point":PLACES, "certificate_count":len(records),
        "records":records, "weighted_character_sum":moment,
        "reduced_forms":forms,
        "scope":"Arb enclosures of explicit arithmetic expressions; analytic and geometric identifications separate."
    },indent=2))
    print("M15 DEDEKIND FIXED MILLION SUCCESS", len(records), flush=True)

if __name__ == "__main__":
    main()
