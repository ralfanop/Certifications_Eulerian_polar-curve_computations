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
