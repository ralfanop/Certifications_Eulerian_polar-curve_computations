# M15 v607 — inverse logarithmic scales in the concrete Jost problem

44 new named theorems in 7 proof modules; exact source closure 415 modules. Lean/Mathlib v4.19.0. The 607-page manuscript and exact TeX/PDF/AUX/ZIP source hashes are unchanged.

## Concrete potential, all inverse-generator orders

Write a=nk, b=n-1, u=1/z. For every fixed complex generator strip, the exact proper-distance potential satisfies

    D(z)^4 P(z) = T(u) + E(z)
    T(u) = (1-2c)/(4(a-bu)^2) + (1-4c)b u^2/(8(a-bu)^4)

with z^N E(z) tending uniformly to zero for every natural N. The error is proved directly from the exponential profile, the logarithmic derivatives L,L1, the exact H, S and the estimate D-H. T is analytic at u=0, so a single convergent coefficient sequence approximates D^4 P at every inverse-generator order. At c=1/2 the germ is -b u^2/(8(a-bu)^4). Composing with the actual inverse distance U(1/r) proves for each N that the remainder after N+1 terms, multiplied by log(1/r)^N, tends to zero. The coefficients are those of T; the approximants use the exact inverse generator, not a finite polynomial in ordinary log(1/r).

## Exact log-log coordinate correction

For x tending to infinity, log D(x) - (2nk x - 2(n-1) log x) tends to C=-2n log(2k)-log 2. Consequently, for ell=log(1/r),

    2nk U(1/r) - ell - 2(n-1) log ell -> -C - 2(n-1) log(2nk).

The log-log term is nonzero for n>1. This is a result for the coordinate, not an assertion that a particular log-log coefficient of the scalar ratio has been established.

## Actual scalar threshold coefficients on every fixed sheet

For every fixed integer sheet, the nonresonant impedance and admittance have the same quadratic expansions (including the explicitly certified quadratic coefficient) as on the physical sheet. For every fixed pair of sheets, their differences divided by r^2 and multiplied by log(1/r)^N tend to zero for every N, in the corresponding nonresonant denominator channel. In the resonant denominator channel the sheet difference itself multiplied by log(1/r)^N tends to zero for every N; the Laurent constants therefore agree on all fixed sheets.

The inherited nonzero cubic and inverse-log-squared jump coefficients at the next radial power still apply. No uniformity across an unbounded sheet index is asserted.

## Precise remaining gap

The all-order potential germ is not an all-order scalar Jost expansion. The nonlinear global Volterra problem must still be expanded with arbitrary-order controlled remainders at successive radial powers, including inverse-log and potentially log-log scales. The existing operator norm transfer only applies when those scalar approximants have been supplied. The five semantic anchors are partial. No manuscript file is edited and no full manuscript certification is claimed.
