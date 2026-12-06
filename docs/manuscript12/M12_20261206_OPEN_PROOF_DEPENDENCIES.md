# Manuscript 12 — outstanding mathematical proof dependencies, 6 December 2026

Source inspected: Manuscript_12_20261202_EQSPACING13.tex, in particular the proof of Theorem 5.16, its explicit-coefficient remark and Section 5.10. This is a living coverage register, not a theorem certificate. A candidate is not green until its exact-head compilation and transitive axiom check pass. A green historical PR is not evidence of integration or coverage of a later manuscript.

## Recovery, not repetition

- PR 848: complex weighted Hilbert basis and unitary identification; previously green, not integrated, conflicts.
- PR 831: summed Fréchet derivative identification; previously green, not integrated, conflicts.
- PR 873: exterior-contour jet cutoff and convergence; previously green, not integrated, conflicts.
- PR 875: general-contour development; previously green, not integrated, conflicts. The relevant general-contour modules have been copied into PR 1068; compile them with the pinned toolchain.
- PR 920: partial analytical obligations, previously green, not a final integrated theorem.
- PR 874: existing Section 5 crosswalk (earlier manuscript version); retain it and reconcile rather than duplicating certified proofs.
- PR 776: historical merged 31-job audit, run 46282766401. Reuse its results; this is not a certificate of all later changes.

## Proof obligations

| Manuscript locus | Mathematical obligation | Current coverage / next proof |
|---|---|---|
| Lemma 5.15 | Exact coefficient oddness, reality and local analyticity | New Theorem515CanonicalParity20261206 and Theorem515HolomorphicCoefficients20261206, 3+5 candidate declarations. |
| Theorem 5.16, leading profile | Holomorphic dependence of the MRS parameter integral, including differentiation under the integral on a common complex neighborhood | Analytic inverse candidate reduces to analyticity of H; that premise must be proved, not installed as a permanent assumption. |
| Theorem 5.16, contour | A common admissible contour on compact positive parameter sets; absolute integrability and uniform distance to the spectra | Existing contour and resolvent modules plus exact-head frozen-inverse audit; remaining joint construction and estimates. |
| Theorem 5.16, localization | Global smooth extensions, agreement of all jets in an open inner interval and bounded derivatives | New Theorem516SmoothProfiles20261206, 8 candidates. Combine with actual positive leading-profile bounds to obtain small-h positive bonds and uniform spectral interval. |
| Theorem 5.16, Freud function | Smooth compactly supported odd extension, strict positivity of the derivative of the leading term on [-1,1], uniform seminorms and monotonicity of the finite h-sum | New Theorem516SmoothFreud20261206, 7 candidates for smooth cutoff, odd higher terms and positive leading slope. Remaining: matching/oddness of the leading primitive, finite-sum derivative bound, compact support and full assembly. |
| Theorem 5.16, actual versus frozen operator | Actual inverse and polynomial jet identity; all-order entrywise remainder without an operator-norm expansion of unbounded formal jets | Existing Theorem516BondTaylor and candidate exact-defect/frozen-inverse modules in PR 1068. Resolve exact-head failures. |
| Theorem 5.16, analytic gluing | Holomorphic dependence of each resolvent coefficient and Cauchy coefficient; equality on overlapping neighborhoods and contour deformation | Still requires proof with the actual operator entries and absolutely convergent sums. |
| Theorem 5.16, residual and stability | Actual orthogonal-polynomial residual, locality/tails and coercive weighted estimate uniform in j/M | Recover earlier green prerequisites, discharge every hypothesis, combine with the analytic and spectral estimates. |
| Theorem 5.16, final statement | Unconditional quantified expansion and uniqueness on compact positive sets | Definition FinalStatement is not a proof. Strengthen admissible-contour hypotheses as appropriate and certify exact original claim. |
| Remark after Theorem 5.16 | Explicit b1 and b2 formulae, including the conditional-walk moments and conversion into Euler-operator derivatives | Separate proof obligation: mean sum of coordinates zero, mean squares (n²−1)/6, unordered-pair sum (n−1)(n²−1)/24; check existing coverage before new declarations. |
| Section 5.10 | Actual half-line reducing subspace and spectral identification, metric/transvection, reciprocal spectrum, angular operator norm and spectral radius | Recover verified weighted-basis and operator prerequisites, distinguish ring identities from full spectral statements. |
| Section 5.10, proportional metric theorem and remark | Uniform all-order metric expansion, contour transport, absolutely summable walk expansion and explicit C1/C2 | Requires completed recurrence theorem and actual operator-entry estimates; do not replace with a finite-matrix formal identity. |
| Section 5.10, curvature | Geodesic/curvature statements on the actual spaces and domains | Earlier ring-level prerequisites do not alone certify the full geometric theorem; verify exact existing theorem coverage. |
| Other sections and Appendix A | Fock, Paley–Wiener, projection, Bernoulli/Appell, Mellin, Malmsten, Rabotnov, correlation, quartic, elliptic/Stieltjes and Lerch statements | Existing results and earlier audit must be mapped against the 2 December TeX. Coverage not fully resolved: do not infer absence from PR title search or repeat a classical proof. |

Classical theorems are to be imported from Mathlib or existing certified repository declarations. When a necessary classical result is not available in either, identify the exact dependency and reference; do not silently add axioms or duplicate the classical theorem. New proof statements must establish the manuscript-specific specialization and discharge its hypotheses.

## New independent proof CI

- .github/workflows/m12-lemma515-canonical-analytic-parity-20261206.yml: 2 jobs, 8 reported candidate declarations.
- .github/workflows/m12-theorem516-smooth-extensions-20261206.yml: 2 jobs, 15 reported candidate declarations.

These workflows compile actual Lean sources and check the transitive axioms. No unchecked placeholder or assumed mathematical conclusion is accepted. The register itself has no certification status.

## Continuation — 6 December

Recovered original (byte-identical) modules and exact prior workflows:
- #848: ActualComplexWeightedHilbert20261201.lean, 24 reports, blob d265d3a9c98057b21ed2bfb290735b889dbb6473.
- #831: JacobiFrechetSummedIdentification20261130.lean, 10 reports, blob 6716aecdd4a30001f462bdba6ee727b8fde2d6c7.
- #873: JacobiInfiniteJetContour20261201.lean, 30 reports, blob 5c612e5649b8dd7439a1faf44b33428ad26b6146.
Historical green results must be revalidated on the integrated checkout. The original 4.35 operator workflows are retained; this does not eliminate the 4.24 compatibility dependency of the final audit.

New proof candidates (not certificates):
- Theorem516ProfileBounds20261206: 2 declarations, uniform global Taylor remainder and strict positive bounded-bond margins.
- Theorem516FreudAssembly20261206: 8 declarations, exact matching on the inner interval, smoothness, oddness, compact support, positive leading slope, literal finite symbol and uniform strict monotonicity.
- Theorem515CommonHolomorphic20261206: 3 declarations, disk-overlap identity using Mathlib identity theorem, common extension and finite-order common domain.
- Theorem516MRSAnalytic20261206: 3 declarations, actual MRS holomorphic integral germ by compactness and dominated differentiation, real analyticity, leading coefficient and denominator.

The existing two matrix workflows each gained two independent jobs. All 16 new declarations remain candidates pending exact-HEAD success.

Remaining even if these candidates become green: uniform seminorm bounds of the exact finite Freud symbol (all derivative orders), actual spectral contour construction and deformation (including winding, integral identities and analyticity of actual unbounded formal insertion sums), Fourier/Cauchy response identification and exact residual/stability assembly, full final quantified theorem, explicit b1/b2 and walk-moment identities, proportional metric expansion and explicit C1/C2, complete semantic audit of the other manuscript sections. No assertion that all remaining mathematical proofs are deposited.

## Actual centered bond coordinates (candidate, 6 December)

The exact-head audit of run 47682465459 verified all ten declarations in Theorem516ActualWalkAverages20261206 before failing closed at the missing explicit-walk contract. The new Theorem516ActualBondMoments20261206 module connects those actual finite conditional ensembles to the centered bond coordinates in the remark after Theorem 5.16 and the proof of Theorem 5.21. Fourteen declarations are candidates for the existing walks check: weighted first and second moments, the shifted statistic, literal centered-coordinate mean and square, and the open/closed sum-of-squares formulae. The actual unordered-pair coordinate product sum, product coefficient extraction, holomorphic extension and the complete explicit b1/b2 and C1/C2 formulae remain open. No new acceptance workflow or final certificate is claimed.

## Actual unordered pairs and second insertions (candidate, 6 December)

Run 47683454741 exposed three proof-elaboration errors in the centered-bond module; repaired the redundant simplification and supplied explicit Nat functions for Fin.sum_univ_eq_sum_range. The new Theorem516ActualPairProducts20261206 contains fifteen audited candidates: reversed triangular weights, actual squared total, literal unordered-pair averages, and averaged one/two insertion sums with the explicit open and closed second-order polynomials. These directly address the shared combinatorial obligations in the two manuscript remarks. Polynomial-product coefficient extraction, holomorphic contour transport and the identification of the infinite summed Euler/Bessel derivatives are not yet certified or replaced by assumptions. Existing acceptance checks remain fail-closed.

## Continuation: actual pairs, metric parity and archived numerical mapping

Run 47688139224 exposed a recursive simp rewrite and ambiguous sum/inequality parsing in the actual-pair module. Replaced the self-rewriting lemma with a single explicit sum congruence; repaired the quantified expression syntax and explicit walk lengths. In the existing Krein audit, added four candidate declarations for parity conjugacy, equality of exponential spectra at opposite parameters, equality of actual diagonal entries at opposite times, and the positive-time metric entry. The latter is the first operator-level step of Theorem 5.21. The partial numerical crosswalk maps the authenticated archives to stable manuscript labels without claiming full rounding-cell coverage. The strict final gates and all original obligations remain unchanged.
