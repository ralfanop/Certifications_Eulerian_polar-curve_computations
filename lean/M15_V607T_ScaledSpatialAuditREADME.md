# M15 v641 — scaled moving-endpoint resummation and absolute leading spatial coefficients

Lean / Mathlib v4.19.0. Successor to v607S, unchanged 641-page manuscript M15_641_Editorial_Revision_8(2).zip. Four semantic rows and all five edition anchors retain source hashes, labels and pages. No manuscript upload or modification. Scope restricted to the spectral/Jost block; other chapters are not edited.

## Mathematical result

The actual complex-frequency central regular frame approaches the fixed zero-energy asymptotic data uniformly on every fixed scaled disk |w|d<=R, with error O(1/d). Subtracting these global data before Cauchy extraction gives positive spatial Taylor coefficients bounded by C||v||/d*(d/2)^m and the actual moving endpoint |w|d<=1 admits a converging central Taylor resummation with error O(d^{-1}2^{-N}). Inward translation of the concrete bounded Eulerian potential profile has weighted polynomial log jets at every order even as the translated logarithm exits its asymptotic regime. The exact inward Laplace moments are the physical spatial primitives; their normalized inverse/iterated logarithmic layers are unique. The leading rank-one term of the actual frequency-coefficient spatial velocity is identified with an error bounded by C t^{m-3}. Its scaled first coordinate has unique absolute log layers at every m>=2. The integrated spatial coefficient residual has bound (A+C log d)d^{m-2}, so normalized by d^{m-1} it is flat at every logarithmic order. The resulting leading growing spatial sector of each actual central parity Taylor coefficient m>=2 has a single unique absolute polynomial array after applying any fixed complex-linear coordinate functional; the array is a frequency-independent scalar multiple of the inward moment array. The universal even rank-one coefficient is exactly (2^{2j+1}/(2j+2)!,0); odd coefficients vanish.

Actual Jost determinants admit the central Taylor resummation at the moving endpoint with exact sheet momentum and arbitrary independently approximated momentum perturbation bounds. Each finite sheet family has uniform determinant error C d^{-1}2^{-N}; after the explicit denominator test, both scalar ratios and the projective resolvent in its previously certified operator norm have error K d 2^{-N}. The preceding v607S point-adaptive dyadic all-cover operator certificate remains unchanged. Arbitrary complex coupling includes c=1/2 and n>1.

The estimates hold for the actual Eulerian geometry under the existing LogGeometry hypotheses, with arbitrary complex coupling, including c=1/2, n>1. The inward logarithmic arrays are independent of frequency and of sheet. The moving Taylor approximation does not purport to separate all subordinate spatial radial coefficients.

## Remaining semantic boundary

These results extract the leading growing spatial sector of each positive energy order, not all subordinate radial sectors or their finite parts. Summation of the full absolute radial/log coefficient hierarchy at the moving endpoint remains open. No fixed common total truncation degree or numerical values of geometry-dependent constants are asserted.

The new moving-frame global Taylor estimate uses the exact outgoing momentum and is uniform on prescribed finite windows of deck indices. The independent outer approximation bounds can be used but a common fixed-order absolute mixed expansion on the entire infinite cover is not proved. Genuine poles are excluded from absolute quotient error estimates. The operator norm is that of the previously defined projective operator, not a claim of unweighted L2 operator norm.

## Local replay

- 56 named theorems in 14 new proof modules.
- 624 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
