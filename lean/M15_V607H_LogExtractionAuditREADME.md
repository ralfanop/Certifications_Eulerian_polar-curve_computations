# M15 v639 — coherent inverse and iterated logarithmic coefficients

Lean / Mathlib v4.19.0. Successor to v607G, semantically pinned to the supplied 639-page manuscript M15_639_Riemann_Fricke.zip. Historical v607H prefix preserves the chronological proof family. The five pinned statements retain exactly the same source lines, numbers, pages and SHA-256 hashes. The manuscript is not edited or uploaded.

## Verified scope

Exact distance-generator reversion modulo a flat remainder, genuine real-analytic three-variable germ, weighted all-order moving-source expansion with fixed inverse-log and iterated-log coefficients, nonlinear fixed-ray radial polynomial extraction and coherent cutoff-independent coefficients, mixed radial/logarithmic endpoint remainder including c=1/2; uniform denominator bounds on arbitrary finite sets of logarithmic sheets.

Write D(x) for the proper distance, ell=log D(x), a=2nk and b=2(n-1). The exact asymptotic coordinate relation is ell=a x-b log x+d+e(x), where x^N e(x) tends to zero for every N. The analytic local inverse of (t,h) -> (t,h-b t log(1+h)) provides a fixed analytic two-variable model with inputs 1/ell and log(ell)/ell. The concrete normalized Eulerian potential matches this model modulo a remainder flat in 1/ell.

For moving integration point v>=1 introduce the three inputs (1/ell,log(ell)/ell,log(v)/ell). The exact shift to ell+log(v) is analytic near the origin. The moving potential has a single homogeneous Taylor series p. After truncation to degrees <N, the error is bounded by C_N (log(ell)/ell)^N v over the whole v>=1 ray, including the region outside the germ's small ball. The fixed source operator absorbs the linear growth via exponential integrability. The nonlinear radial coefficients inherit a uniform bound H_j (log(ell)/ell)^N on s>=1. Fixed-source and nonlinear radial polynomials are constructed via coefficientwise integrals. For m<N their m-th inverse-log coefficient is independent of cutoff N. At source order m, the coefficient is an actual polynomial in log(ell) of degree at most m, given by a finite subset sum of fixed absolutely convergent integrals. The iterated-log polynomial recursion is certified through every nonlinear radial layer; at inverse-log order m its degree is at most m. 

At the matching point the actual outgoing scaled Riccati solution is approximated by the polynomial endpoint with radial cutoff J and independent log cutoff L. Its error is bounded by E_J r^(2J+2) + sum_(j=0)^J H_j (log(ell)/ell)^L r^(2j), where r=1/D(x). All constants may depend on geometry and orders but not x or the matching point s>=1 for the layer estimates. The exceptional c=1/2, n>1 case is included: the germ has a nonzero degree-two leading term; the j-th radial layer decays at least as ell^(-2(j+1)), with explicit scaled limit (2nk)^(2(j+1)) halfBeta^(j+1) U_j(1). Nonvanishing of every U_j is not asserted.

## Denominators

For every finite S subset of Z there is delta>0 and a common sufficiently small positive radius such that |A_j(r)|, |B_j(r)| and |A_j(r) B_j(r)| are bounded below by delta*r for every j in S (constants can first be different, then minimized). In a regular channel the lower bound is constant, half the norm of the zero-frequency value. In a resonant channel the coefficient of r is nonzero and the other channel is regular. Approximate denominators with errors <=delta*r/2 remain nonzero. Quotient errors are estimated explicitly using the numerator and denominator perturbations. These are statements about arbitrary finite sheet sets, not uniformity over all integers at once.

## Semantic boundary

The coefficient extraction and nonlinear endpoint error are proved on the real generator ray (positive imaginary q); no uniform extraction on unbounded sheet index is asserted. Full propagation of the new all-order inverse and iterated logarithmic coefficients to the global scalar ratios remains open.

No new full operator-norm logarithmic expansion of the global resolvent is asserted. Uniformity over the entire infinite sheet family in a joint limit, and complete global coefficient transfer, remain open.

Semantic rows marked partial. No claim that the full generalized asymptotic series converges in a joint frequency-sheet limit; no ordinary unweighted L2 limiting resolvent is asserted.

## Local replay

- 109 named theorems in 18 new proof modules.
- 478 repository source modules in the audit dependency closure.
- Exact source hashes checked; all named kernel dependencies traversed, only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
