# Manuscript 12 — Section 5 semantic and kernel audit (2026-12-01)

Reference: Manuscript_12_20261129_ARCCOT.pdf (91 pages), corresponding TeX manuscript, pp. 36–42. This is a partial crosswalk, not a whole-manuscript certification.

| PDF reference | Lean evidence | Remaining semantic obligations |
|---|---|---|
| (175)–(176), p.36 | UniformLanczos.ActualOrthogonalFamily20261129, ActualOrthogonalJacobi20261130, ActualParityMultiplication20261130, ActualWeightedHilbert20261130 (#827); ActualComplexWeightedHilbert20261201 (#848, pending) | actual complex half-line recurrence, reducing subspace of bilateral zero-extension |
| (177) | Existing support and residual chain | Full identification with the exact integral Freud identity must be checked against statements |
| (178)–(182), pp.36–37 | JacobiSchwartzFrechetTransport20261129, JacobiDKActualGram20261127, JacobiSummedSchwartzLocality20261130 (#828); JacobiFrechetSummedIdentification20261130 (#831, pending) | Actual derivative identification and precise weighted path estimate; review every assumption |
| (183)–(185), pp.37–38 | UniformLanczos support/residual modules | Audit uniform constants and hypotheses |
| (186)–(193), pp.38–40 | Rate514ConcreteBridge, Rate514ActualIntegralResidual, Rate514ActualOperatorCertificate | Check construction and discharge of all LocalOperatorCertificate fields, actual residual, coercivity and uniform constants; no unconditional claim here |
| (194)–(195), pp.40–41 | Existing saddlepoint and profile modules | Audit higher Gaussian remainder and uniformity |
| (196)–(200), pp.41–42 | JacobiResolventWeights20261127, RecurrenceAllOrder20261127, JacobiAnalyticResolvent20261130 (#829), JacobiNormalizedCauchy20261130 (#832), JacobiHigherJetSpatialRemoval20261201 (#849), JacobiInfiniteJetContour20261201 (#873, pending) | Exterior contour convergence is not the manuscript's general spectral contour. Actual smooth-bond O(h^N) remainder, contour deformation, holomorphic dependence and uniformity must be checked separately. |

The workflow checks the two pinned toolchains on one exact checkout. Missing pending modules are reported as missing, never counted as certified. The strict mode is required after all relevant PRs are integrated. A successful kernel audit does not automatically establish semantic equivalence to every numbered equation in the PDF. No numerical Arb claims are made by this workflow.
