#!/usr/bin/env python3
"""M15 v641, Ch. 19. Rigorous numerical enclosures, not proofs of identities."""
import hashlib
import json
from flint import arb, acb, ctx, fmpz, __version__

BITS = 3_600_000
PLACES = 1_000_001
rows = []

def require(test, label):
    if not test:
        raise ArithmeticError(label)

def certified_rounding(name, x, places):
    # Rounding cell test implemented via exact integral floor of scaled ball.
    scaled = x * (fmpz(10) ** places) + arb(1)/2
    k = scaled.floor().unique_fmpz()
    require(k is not None, name + ": ambiguous rounding")
    require(scaled > arb(k) and scaled < arb(k+1), name + ": not strictly inside cell")
    digits = str(k)
    rows.append(dict(quantity=name, bits=ctx.prec, places=places,
                     rounded_scaled_integer_sha256=hashlib.sha256(digits.encode()).hexdigest(),
                     leading_integer_digits=digits[:60],
                     trailing_integer_digits=digits[-25:], length=len(digits),
                     relative_accuracy_bits=x.rel_accuracy_bits()))
    print(name, ctx.prec, places, rows[-1]["rounded_scaled_integer_sha256"], flush=True)

def strict_truncation(name, x, decimal, places):
    from flint import fmpq
    lo = fmpq(int(decimal.replace(".", "")), 10**places)
    hi = lo + fmpq(1, 10**places)
    require(x > arb(lo) and x < arb(hi), name + ": truncation fails")
    rows.append(dict(quantity=name, bits=ctx.prec, printed_decimal=decimal,
                     places=places, enclosure=x.str(places+8), result="strict truncation"))
    print(name, "strict truncation", x.str(places+8), flush=True)

ctx.prec = 256
rho = acb.zeta_zero(1)
require(rho.real.is_exact() and rho.real == arb(1)/2, "rho1 real part")
strict_truncation("eq:rh-first-zero (ordinate)", rho.imag, "14.13472514173469", 14)
strict_truncation("eq:rh-first-pole (ordinate)", rho.imag/2, "7.06736257086734", 14)

ctx.prec = BITS
r = arb(2).sqrt()
eta = r-1
lam = eta**2
c6 = (arb(5)/2).sqrt()
for name, val in [("eta4=sqrt(2)-1", eta), ("lambda0=eta4^2", lam),
                  ("sqrt[4](lambda0)", eta.sqrt()), ("C6", c6),
                  ("log(4)", arb(4).log()), ("sqrt(8/5)", (arb(8)/5).sqrt())]:
    certified_rounding(name, val, PLACES)

# Independently evaluated modular function. This is a numerical enclosure
# test at a specified argument; exact equality is an analytic theorem.
tau = acb(0, r)
ml = tau.modular_lambda()
mj = tau.modular_j()
require(ml.imag.contains(0) and mj.imag.contains(0), "imaginary parts must enclose zero")
certified_rounding("lambda(i sqrt(2)) (real part)", ml.real, PLACES)
certified_rounding("j(i sqrt(2)) (real part)", mj.real, PLACES)
require(abs(ml.real-lam) < arb(10)**(-PLACES), "lambda agreement")
require(abs(mj.real-8000) < arb(10)**(-PLACES), "j agreement")
require(abs(ml.imag) < arb(10)**(-PLACES), "lambda imaginary bound")
require(abs(mj.imag) < arb(10)**(-PLACES), "j imaginary bound")
require((ml.real-lam).contains(0) and (mj.real-8000).contains(0), "interval consistency")
# Compare the two independent rounded lambda values.
require(rows[-2]["rounded_scaled_integer_sha256"] == rows[3]["rounded_scaled_integer_sha256"],
        "modular/algebraic lambda rounding differs")
print("Modular evaluations agree within 10^-1000001; not a proof of exact equality.", flush=True)
with open("arb_results.json", "w") as f:
    json.dump(dict(python_flint=__version__, results=rows), f, indent=2)
