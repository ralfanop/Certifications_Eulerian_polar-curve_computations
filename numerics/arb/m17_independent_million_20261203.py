#!/usr/bin/env python3
"""Independent M17 check of the two closed forms at 3,600,000 bits.

The reference hashes are the decimal-string hashes printed by successful
#704 run 46047503319, job 140670325490. This script does not import the
original certificate generator or use its stored numerical output.
"""
import hashlib
import json
import sys
from pathlib import Path
import flint
from flint import arb, ctx, fmpz

WORK_BITS = 3600000
PLACES = 1000001
MIN_REL_BITS = 3500000
assert flint.__version__ == "0.9.0"
ctx.prec = WORK_BITS
sys.set_int_max_str_digits(0)
scale = fmpz(10) ** PLACES

def check(label, ball, expected):
    assert ball.is_finite() and ball > 0
    acc = ball.rel_accuracy_bits()
    assert acc >= MIN_REL_BITS
    lo, hi = ball.lower().fmpq(), ball.upper().fmpq()
    assert 0 < lo <= hi
    # Exact integer arithmetic: translate both endpoints by half a unit
    # in the last decimal place. They must lie strictly inside one cell.
    lower_num, lower_den = 2 * lo.p * scale + lo.q, 2 * lo.q
    upper_num, upper_den = 2 * hi.p * scale + hi.q, 2 * hi.q
    m, rem_lo = divmod(lower_num, lower_den)
    k, rem_hi = divmod(upper_num, upper_den)
    assert m == k and rem_lo > 0 and rem_hi > 0
    digits = str(m // scale) + "." + str(m % scale).zfill(PLACES)
    assert len(digits.split(".")[1]) == PLACES
    digest = hashlib.sha256(digits.encode("ascii")).hexdigest()
    assert digest == expected, (label, digest, expected)
    print("PASS", label, "relative_bits", acc, "sha256", digest, flush=True)
    return dict(name=label, working_bits=WORK_BITS, relative_accuracy_bits=acc,
                decimal_places=PLACES, rounded_decimal=digits,
                rounded_sha256=digest, lower_endpoint_exact=str(lo),
                upper_endpoint_exact=str(hi), strict_cell=True)

def main():
    root = arb(2).sqrt()
    # asinh(1) = log(1+sqrt(2)); evaluate the inverse hyperbolic function
    # directly, and form the area by a different arithmetic ordering.
    h = arb(1).asinh()
    l8 = h / root
    area = arb.pi() * (root - h) / root
    results = [
        check("L8 closed form via asinh", l8,
              "87f811c9d77aa0feb605a074bce597bb29c73dc8de4738eace94af2ee0ced597"),
        check("Cassini area via asinh", area,
              "e87ae6bf200f9e5e78b01479aaded5a0037952e7014f1d003b1cd9430706ccce"),
    ]
    Path("m17-independent-million-certificate.json").write_text(
        json.dumps(dict(status="CERTIFIED", reference_run=46047503319,
                        reference_job=140670325490,
                        backend=flint.__version__, values=results), indent=2),
        encoding="utf-8")
    print("SUCCESS M17 INDEPENDENT MILLION-PLACE CHECK", flush=True)

if __name__ == "__main__":
    main()
