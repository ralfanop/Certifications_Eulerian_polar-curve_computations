# M15 v607 — Jost logarithmic scales and operator norm

75 new named theorems in 10 proof modules; exact source closure 408 modules. Lean/Mathlib v4.19.0. The 607-page manuscript, its TeX/PDF/AUX and original ZIP hashes are unchanged.

## New unconditional certifications

- Uniform backward transport from proper distance d=1/r to the center in the free hyperbolic frame, using the concrete potential's O((1+t)^-4) bound and a compactified integration variable. No exponential-in-d loss remains.
- For every fixed pair of integer sheets i,j, the difference of their actual center states (A_j-A_i,B_j-B_i) is O(r^2). Individual center limits agree on all fixed sheets; the two linear resonance denominators have the physical-sheet slopes on each sheet. The Wronskian is eventually nonzero on each fixed sheet.
- For any scalar normalization s(r) with s(r) Delta_ij(r) tending to L, the actual impedance difference has limit L/A_0^2 under the same normalization when A_0 is nonzero, and the admittance difference has limit -L/B_0^2 when B_0 is nonzero. The resonant-channel normalization is s(r) r^2; its corresponding limit is L B_0^2 (odd) or -L A_0^2 (even). These apply to the previously verified cubic and half-coupling inverse-logarithmic determinant jumps.
- The exact normalized resolvent differences converge in the operator norm of CoreOp, the existing exponentially weighted L2-to-L2 space. In the regular case the coefficient is (-L/B_0^2) EvenOp(0) + (L/A_0^2) OddOp(0). In the even/odd resonant cases it is -L A_0^2 EvenOp(0) or L B_0^2 OddOp(0), respectively. The two analytic parity cores are linearly independent: the continuous weighted kernel lift is injective, and the even/odd basis initial data distinguish the two cores. These limits are nonzero whenever L is nonzero.
- In particular, at c=1/2, n>1, i != j, L=(8/3)(n-1)/(2nk)^2 (j-i) 2*pi*i. The scalar jump in each nonresonant denominator channel has an inverse-log-squared cubic leading scale; the operator jump has that scale in the regular case and r/log(1/r)^2 in the resonant cases.

## All-order transfer and obstruction

For every truncation order N, on a common energy neighborhood for all sheets, arbitrary scalar approximants U,V satisfy an operator norm bound of the form

    C r^(2N) (1+|U|+|V|) + M (|A/B-U|+|B/A-V|).

The first term controls the analytic parity cores; the second term controls scalar approximation error. The finite geometric inverse expansion has an explicit geometric residual, and division has a quantitative perturbation estimate.

A finite polynomial in t=log(1/r) at every power r^m cannot account for a nonzero r^m/t^2 leading coefficient with next-power O(r^(m+1)) remainder. The proof uses real-polynomial asymptotics and a norm-one Hahn-Banach functional for vector-valued coefficients. It is applied to the actual scalar sheet differences (in nonresonant denominator channels) and actual weighted operator-norm sheet differences, with m=3 in the regular case and m=1 for the resonant operator cases.

This obstruction does not prohibit a generalized expansion including inverse logarithms. It proves that the narrower finite-polynomial-log scale cannot yield the requested all-sheet all-order result. No concrete scalar expansion with inverse-logarithmic coefficients to arbitrary order has been established here; the operator transfer theorem cannot supply those scalar coefficients or their remainder bounds. The five semantic anchors therefore remain partial. No claim of full manuscript formalization is made.
