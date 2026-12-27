# M15 v639 — actual global threshold coefficients and joint sheet limits

Lean / Mathlib v4.19.0. Successor to v607I, pinned to the unchanged 639-page manuscript M15_639_Riemann_Fricke.zip. Five semantic anchors retain their original exact source hashes, labels and page numbers. No manuscript upload or modification.

## Actual global coefficients

Frequency-independent actual absolute scalar threshold coefficients (regular through quadratic order, resonant Laurent through the constant order) on every fixed sheet; explicit nonzero global normalized pair-jump coefficients, including exceptional c=1/2, n>1. A cofinal joint growing sheet window with uniform scalar errors and denominator bounds. Exact convergent deck-coordinate inverse-logarithmic expansion and iterated-log Taylor remainder at every truncation order on that window.

Let A0 and B0 be the zero-energy Jost center data, which cannot simultaneously vanish. Set eta_A(r)=r if A0=0, and 1 otherwise; define eta_B analogously. Set a*=A0 if A0!=0 and 1/B0 otherwise, and b*=B0 if B0!=0 and -1/A0 otherwise. These nonzero limits of A_j/eta_A and B_j/eta_B are independent of every fixed sheet j. Let s(r)=r^(-3) for c!=1/2 and log(1/r)^2*r^(-3) for c=1/2. With Lambda = the previously certified concrete unit determinant jump (cubic or inverse-log-square cubic), the actual pair coefficients are

- s(r)*eta_A(r)^2*(I_j-I_i) -> (j-i)*Lambda/a*^2;
- s(r)*eta_B(r)^2*(H_j-H_i) -> -(j-i)*Lambda/b*^2.

The actual operator jump, scaled by s(r) and additionally by r^2 in either resonance, converges in the weighted operator norm to (j-i) times the explicit sum of the corresponding core terms, with only the resonant term retained in a resonance. All three unit coefficients are nonzero when c!=1/2 or 1<n.

The absolute weighted resolvent has the same explicit constant, linear and quadratic coefficients on every fixed sheet in the regular case. In the even resonance its pole-subtracted constant is C0 - (impedanceQuadratic/(-1/A0^2)^2)*E0; in the odd resonance it is C0 - (admittanceQuadratic/(1/B0^2)^2)*O0. These follow from the actual scalar limits and analyticity of the energy cores, not merely the formal Mobius series.

## Joint limit and all-order translation

For fixed geometry, coupling and positive weight parameter, a single integer W(r) tends to infinity as r decreases to zero. Eventually, for every pair |i|,|j|<=W(r), all actual normalized pair-jump errors, absolute threshold errors and regularized Jost-data errors are less than 1/(W(r)+1). Both individual denominator norms and their product are bounded below by delta*r, where delta=min(|a*|/2,|b*|/2,|a*b*|/4)>0, and the actual Wronskian is nonzero. The proof is a finite-intersection diagonal argument, with a cap W(r)<=floor(sqrt(ell)/(4*pi)), ell=log(1/r). It does not provide an explicit lower growth rate or a common radius for all integers.

For d_j=2*pi*i*j, write ell_j=ell-d_j. On the same window |d_j/ell|<=1/(2*sqrt(ell)). For all a,N the Taylor polynomial of ell_j^(-a-1), consisting of the first N binomial terms, has error <=C_(a,N)*|d_j|^N/ell^(a+1+N), with finite positive constant given by a convergent geometric-weighted binomial sum. The infinite series converges to the translated inverse power. For the iterated logarithm log(ell_j), the Taylor polynomial through degree N has error <=2*|d_j|^(N+1)/ell^(N+1). The uniform bound for each truncation is independent of the sheet index except for the explicit displacement factor.

## Semantic boundary

The full nonlinear absolute radial/logarithmic series for the interacting global Jost ratios is not constructed at all orders. In particular the principal-ray moving-endpoint parity values in v607I require further singular matching; deck-coordinate translation alone does not supply those coefficients. The window has no certified explicit lower growth rate.

The full all-order absolute weighted-operator expansion remains open for the interacting potential. Joint uniformity is proved on a growing cofinal window, not on the entire integer family at a common radius or uniformly in geometry/coupling/weight.

The obstruction in v607I to an all-integer uniform bound on normalized jumps remains valid; it does not preclude sheet-dependent expansions. Free Ellis is separately covered by v590Q. No assertion about ordinary unweighted L2 limiting resolvents. Five semantic rows remain partial.

## Local replay

- 60 named theorems in 7 new proof modules.
- 494 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
