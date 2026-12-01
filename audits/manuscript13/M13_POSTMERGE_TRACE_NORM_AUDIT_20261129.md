# M13 — post-merge audit and residual obligations, 29 November 2026

## Source boundary

This is a source-level crosswalk, **not an exhaustive audit of the current manuscript PDF**. The exact requested `Manuscript_13_20261126_PROP44_EQ50_SPACING(2).zip` was not recovered from the accessible conversation/library search. The two available written certification records are `docs/manuscript13/Manuscript13_Certification.md` (2/5 November version, recorded 7 November) and `audits/manuscript13/M13_CERTIFICATION_CROSSWALK_20261126.md` (a different 26 November PDF, REMARK48_CUT, 42 pages and 132 equations). Neither substitutes for the exact requested PDF. Numbering below is historical unless confirmed against that PDF.

## Exact merge verification

PR #720 head 99fe5d2789eb817b6e4a79b3a0c135263a03b089 merged at a95a11667a78bb11c5037241e23c35876479fbab. The GitHub Actions REST collection filtered by that merge SHA returned three successful push runs:
- 46272922811, M13 complex Gram and spectral audit. Actual jobs and logs checked: 257 declarations in Gram job; 303 in spectral job, including 12 Gram + 46 spectral declarations, no additional axioms beyond propext, Classical.choice and Quot.sound.
- 46272922773, M13 baseline/final bridges; success.
- 46272922750, M12 regression; success.

These 303 are the unique count for the 19-module specialist chain, not the total manuscript declaration count. The old count 2547 over 792 modules was a historical checkpoint in the separate GegenbauerFock record and must not be simply added to 303. All 25 files in lean/Manuscript13 exist on main; 19 were included in the above specialist chain. The other six require their independent audits or a common-head cumulative replay.

## Original manuscript source-level crosswalk

| Historical result | Concrete source on main | Boundary |
|---|---|---|
| Def. 2.1 / Prop. 3.1 | GegenbauerFock.Manuscript13Measure: isProbability, moment_even, moment_odd, J_ratio | Actual normalized density, even/odd moments; exact current numbering not checked |
| Prop. 3.2 | UltrasphericalAffineJacobian, UltrasphericalMeasureDensity, UltrasphericalGammaDensity | Actual Beta transport chain to be checked against PDF and exact common head |
| Props. 3.3, 3.4, 3.6 | Section3Ultraspherical, Manuscript13Fourier: Phi_series, Phi_bessel', proposition_3_4, proposition_3_6 | Fourier characteristic-function series, Bessel and Eulerian specializations |
| §4 original, Table 1 | Section4Resolvent: theorem_4_1, extension/diagonal, corollary_4_2, proposition_4_3, proposition_4_4, table_1 | Full Hankel Y_{1/2} formula has explicit classical input; spherical marginal likewise must be distinguished from its consequences |
| Prop. 5.1 / Cor. 5.2 | UltrasphericalSturmLiouville* modules, including RealClosureSelfAdjoint, MonicRealL2HilbertBasis and ExactGegenbauerSpectralClosure | Actual closure, eigenbasis and resolvent source modules exist; no new all-statement exact-PDF audit claim |
| Def. 6.1 / Thms. 6.2–6.4 | Intrinsic Fock and coefficient modules, Section6Corollaries | Concrete adjoint and coefficient formulas; check each current numbered statement separately |
| Props. 6.5–6.6 | Section6Corollaries.proposition_6_5, EulerianStateShi.proposition_6_6 | Actual Hilbert-basis energy and Eulerian Shi state identity |
| §7 | Section7Intertwining, Section7Closed: theorem_7_3_closed/dense/intertwining, corollary_7_4_* | Concrete maximal Fock differential graph and transported real closure/complexification; compare exact domains and all statements |
| Thm. 8.1, Prop. 8.2 | Section8Section9, Section8SchattenDomination | Exact rank, norm and HS tail; older Schatten statement via approximation bounds is not itself full abstract Schatten membership |
| Prop. 9.1 / Lemma 9.2 | Section8Section9.proposition_9_1, lemma_9_2_graph, lemma_9_2 | Kernel and graph statements present; exact PDF match not verified |
| Prop. 10.1 and original comparison | Section10Comparison.proposition_10_1, eq_d4_bessel, eq_gegen_resolvent | FunkHeckeFormula is explicit classical premise, not a proved new result; normalized multipliers are derived |
| Revised §§11–12 and remaining displays | Exact requested PDF unavailable | Not individually inventoried; no full coverage claim |

## Additive 23–29 November crosswalk

| Source according to 26 Nov ledger | Module / status | Remaining obligation |
|---|---|---|
| §4.3, before Prop. 4.9 | CostaNatarioMagnetic20261123 | Algebraic gauge identities, not manifold line-integral realization |
| Prop. 4.9 (60)–(63) | GlobalHolonomy20261124 | Actual smooth phase and path integral, differential identity, unbounded magnetic operator domain/adjoint/resolvent |
| Prop. 4.11 (64)–(73) | EllisBronnikov20261124, EllisFourier20261124, EulerianPositiveDefinite20261124 | Check actual full transform and complex positive definite kernel, explicit Fubini integrability, geometry vs scalar algebra |
| Cor. 4.12 (74)–(77) | 19-module chain including EllisComplexGram20261128, EllisComplexSpectral20261128; post-merge success | Real Gram=actual complex weighted resolvent, weak H², positivity, selfadjointness, compactness, exact trace, nuclear decomposition, complete eigenbasis and multiplicity, basis-independent positive spectral determinant and determinant of finite spectral compressions are certified. Existing generic CFC S₁ interface and arbitrary finite-rank determinant approximation are separate tasks. |
| Prop. 4.13 (78)–(81) | CrossThroatElliptic20261125 and CrossThroatLemniscate20261126; #634 merged at 0839e996, exact-head CI 45986619525 success | Real lemniscate/Beta/Gamma evaluation certified; general M12 Z normalization remains conditional; analytic AGM identity remains classical input, not proved by Arb |
| Thm. 4.15 (82)–(85) | MellinRindler20261124, MellinL2LogJacobian20261124, MellinPlancherelMultiplier20261124 | Actual logarithmic unitary and Fourier band projection/norm; differential generator closure and full complex convolution identification still need checking |

## New candidate modules

EllisTraceNorm20261129 defines the extended variational trace norm using **two independently varying finite orthonormal systems**, not just a diagonal norm in a selected eigenbasis. Candidate proofs give its exact value on positive summable diagonal operators, the exact spectral cutoff tail, convergence to zero, and the same determinant limit on every complete spectral basis. A finite complex product perturbation bound is also included.

EllisCFCTrace20261129 connects the already integrated complex operator to the independently existing general `ProbabilisticTheory.IsTraceClass` and CFC absolute-value trace norm in GegenbauerFock.PhyslibTraceBasisIndependence. It aims to prove literal membership, exact norm pi/(4aκ), agreement with the variational formula and genuine CFC trace-norm convergence of spectral sections. These are **candidates until exact-head CI**.

The arbitrary finite-rank approximation theorem (including non-selfadjoint, noncommuting approximants) is not yet discharged. A direct route is: use a common finite-dimensional invariant space for finite-rank S and T; prove determinant multiplicativity there; for positive T use (I+T)^{-1} contraction and trace ideal inequality; show |det(I+E)-1| ≤ exp(||E||_1)-1 for arbitrary finite-rank E via complex Schur triangularization and orthonormal diagonal trace-norm domination. Then the triangle inequality and spectral sections imply the desired common limit. The finite complex product bound is one step, not the Schur or ideal argument itself.

The new workflow separately builds the historic top-level modules, the 303-declaration specialist chain plus new variational module, and the CFC dependency chain plus new bridge. A successful build alone cannot establish semantic equivalence to unseen PDF statements. No changes to existing source statements, Arb certificates, Lean v4.35.0-rc3 or Mathlib 0272bbe1c093d038d7257ab15306abd58245f9ff.

## Final completion criteria

Recover the exact PDF/TeX with checksum; enumerate all numbered statements, equations and substantive unnumbered claims; match to declarations and inspect hypotheses and definitions; separately classify classical inputs, computational Arb facts and new mathematical claims; complete arbitrary finite-rank determinant approximation and the outstanding geometric/dilation/quartic obligations; rerun on one exact integrated HEAD. Do not mark the entire manuscript complete before these criteria are met.
