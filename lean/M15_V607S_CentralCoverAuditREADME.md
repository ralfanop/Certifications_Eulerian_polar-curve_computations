# M15 v641 — absolute central coefficients and unweighted complete-cover refinement

Lean / Mathlib v4.19.0. Successor to v607R, unchanged 641-page manuscript M15_641_Editorial_Revision_8(2).zip. Four semantic rows and all five edition anchors retain source hashes, labels and pages. No manuscript upload or modification. Scope restricted to the spectral/Jost block; other chapters are not edited.

## Mathematical result

The actual zero-energy central parity frame in additive logarithmic distance satisfies an exact backward Volterra system with radial degrees 1, 2 and 3. Every radial degree has a recursively defined bounded profile, whose fixed polynomial arrays separate inverse and iterated logarithmic powers at every order. The coefficient arrays of the radial profiles are unique at a prescribed additive spatial coordinate. At arbitrary nonnegative physical distance, the energy coefficients in the exact zero-energy coordinates are determined by a single frequency-independent integral recurrence with center initial data; the actual entire energy series is recovered. These constructions allow arbitrary complex c, including c=1/2 and n>1. The reconstructed parity position and momentum states have absolutely summable entire frequency series at every fixed nonnegative spatial point. The finite central radial truncations satisfy the exact degree-shifted backward equation. The actual zero-energy central frame differs from the first N radial sectors by O(exp(-N ell)), uniformly in additive log distance s>=1 for ell>=0. The two parity columns simultaneously have an absolute separated mixed expansion, with a radial remainder C exp(-N ell) plus the sum of D_m exp(-m ell)(log(ell)/ell)^L over retained sectors.

Both actual entire Jost determinants have a certified starting truncation depth on every regular logarithmic-cover point, independent of the requested refinement index. All subsequent partial sums at that depth plus m have nonvanishing approximate denominators and, simultaneously, both unnormalized reciprocal ratio errors are bounded by 2^{-m}. On |energy|<=R/4 the finite core polynomial uses a separately certified initial degree, also independent of m. Its actual weighted operator-norm error is at most 2^{-m}, with the same refinement index for every integer deck index. The norm is not divided by a sheet envelope or denominator. The assertion includes every regular sheet, with constants independent of winding. The actual weighted kernel action is identified.

Here the actual operator is a continuous linear map from the exponentially weighted L2 space with weight s to the weighted L2 space with weight -s, where s is the previously certified coreWeight(c,R). This is not an unweighted L2 norm statement. The complex coupling c is unrestricted, including c=1/2, and the generator satisfies the prior concrete geometry hypotheses. The unweighted error has one common dyadic refinement index after point-dependent initial degrees. The zero-energy central spatial layers are independent of frequency and sheet, but the actual singular moving positive-energy expansion requires additional work.

## Remaining semantic boundary

The full absolute mixed expansion of the positive-energy parity frame evaluated at the singular moving matching point d=1/r is not inferred merely from its exact entire energy recurrence and the separate zero-energy spatial arrays. Higher positive-energy spatial finite parts must still be separated and matched. No numerical evaluation of the coefficients or analytic envelopes is claimed.

The initial Taylor polynomial degrees depend on the point of the logarithmic cover, especially near genuine poles or unbounded windings. A common *total* degree across all sheets is not asserted. Poles themselves are excluded from absolute errors. These are finite analytic resummations, not a common fixed-degree threshold transseries. The core operator acts between the previously certified weighted L2 spaces in its specified energy domain.

## Local replay

- 86 named theorems in 14 new proof modules.
- 609 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
