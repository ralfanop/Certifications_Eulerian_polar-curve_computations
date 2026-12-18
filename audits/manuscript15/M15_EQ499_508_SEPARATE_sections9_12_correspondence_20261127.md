# M15 §§9–12: manuscript-to-Lean correspondence audit, 2026-11-27

## Scope and criteria

Source: Manuscript_15_20261125_EQ499_508_SEPARATE.pdf, 146 pages, §§9–12 (printed pp. 96–134 inspected; numbered statements below). This inventory covers all 31 numbered theorem/proposition/corollary/lemma/conjecture entries in those sections, but it is not yet a proof-complete or equation-by-equation audit. A declaration is counted only once by module/name, not once per CI or dependency compilation. “Partial” means some relevant formal declarations exist; it does not certify the whole manuscript statement. “Unmapped” means no exact correspondence established in the ten modules inspected, not proof of absence across the entire repository. Candidate modules are not treated as certified.

Main snapshot: 93dc60f93a344144f8bc2ca35421fa6f5775897d. The ten listed Lean source blobs were read on this snapshot. CI references are successful historical exact-HEAD runs, not a single combined compilation of this main snapshot.

| Module (under lean/Manuscript15/) | PR | Source blob SHA | Audited declaration inventory | CI run |
|---|---:|---|---:|---|
| CrossQuarticCurve20261125.lean | #613 | b62e7c186b615468ad92061a46b0c626103ccca6 | 20 | 45607167782 |
| CrossQuarticFibreClassification20261125.lean | #613 | a2e4bd109e22e8b518076215669913ee276d981a | 3 | 45607167643 |
| CrossQuarticFinitePeriod20261125.lean | #613 | 4f4de00fd86c91b07ac2dd99bb8e66abaadda38b | 6 | 45607167482 |
| CrossQuarticPeriodDifferential20261125.lean | #613 | 173107d509a1344f53440103d989ef0d5c3b43b9 | 4 | 45607167532 |
| CrossQuarticImproperPeriod20261125.lean | #625 | 2c707a226c1e4b14dc39b141331d51e15299fc3b | 7 | 45710059640 |
| Sections9To12Geometry20261125.lean | #623 | b7947501ed1683c31c37017dd4edd39876f5381f | 26 | 45776973062 |
| GeometryAnalysis20261126.lean | #626 | d0fb9fa339968bc1c9c04e923463a94f2fa7fca8 | 23 | 46011518125 |
| HydraulicIntegrals20261126.lean | #627 | 3e1fabaa1f0bdd69dddbf9940dd6f13413b195a1 | 16 | 46011532075 |
| DeltoidArclength20261127.lean | #669 | 1971276cdad09a9fca94e61b157d14b5c0cf03ce | 4 | 46012151293 |
| QuarticUniformTransfer20261127.lean | #670 | 0d4b2a6f5d51fcddf5e85e5cc5cdb999af4cba8a | 2 | 46015041289 |

Total 111 printed declarations in ten files. This is not a count of distinct mathematical results or a percentage of manuscript completion. The #625 CI log (job 139541857312) explicitly verifies seven declarations, not six; its PR title uses an equation number from another version. In this frozen manuscript equation (555) is a Dirichlet eigenvalue upper bound; the improper elliptic-period identity is equation (614). No inference about (555) follows from #625.

## Numbered-statement coverage matrix

| Manuscript statement | Relevant integrated evidence | Remaining obligations / scope |
|---|---|---|
| Prop 9.1 Junction and Fourier tail | #626 one-sided smoothing/derivative ingredients (not a Fourier-tail proof) | Exact jump, tangent angle and Fourier asymptotic proof unmapped |
| Thm 9.2 Centred anisotropic aperture | none mapped | Exact supremum and geometric admissibility |
| Prop 9.3 Self-dual rotation amplitudes | #623 self_dual_agnesi; #627 orbit_density_integrable; #613/#625 self-dual elliptic period | General real/imaginary amplitude, monotonicity uniqueness, singular value, complex continuation and genus not fully mapped |
| Prop 9.4 Metric and curvatures | #623 ridge_metric_determinant, positivity, normal orthogonality and norm; #626 immersion derivatives and second_form_* | Assemble all metric/curvature formulae and hypotheses with geometric normalisations |
| Cor 9.5 Exceptional crease curvature | #623 neck_curvature_zero_iff; #626 neck_gaussian, neck_mean | Torsion, one-sided angle, full geometric correspondence |
| Prop 10.1 First-order splitting of a circular doublet | none mapped | Shape derivatives with Dirichlet/Neumann doublets |
| Thm 10.2 Dirichlet spectral stability under radial smoothing | none mapped | Domain inclusion and min-max for Dirichlet spectrum |
| Prop 10.3 Transformation tensor | #623 tensor_det, tensor_inverse_left/right, tensor_quadratic_form/positive, throat_characteristic, golden_throat_roots | Complete pullback and physical PDE identification |
| Cor 10.4 First-order parity selection | none mapped in these ten files | Field reflection and derivative of Maxwell pencil |
| Thm 10.5 Positive Gaussian mixture of the rotation law | #623 self_dual_agnesi | Actual Gaussian double integral, positive measure, justified exchanges |
| Prop 10.6 Transmission eigenchannels and recovery | #626 flux_difference, flux_rayleigh_bounds, transmission_lower_norm/recovery_bound/recovery_sharp, selectivity_interval | Only under stipulated flux/lower-bound/attainment hypotheses; compression and spectral realization remain to be matched |
| Prop 10.7 Analytic extension of polar junction | #623 node_factorization | Actual analytic germs, inverse-function chart and ordinary node |
| Prop 10.8 Area increment and nodal smoothing | #623 quartic_difference/nonnegative, quartic_area_primitive, quartic_central_height_squared; #626 rounded_* and smoothing_integral | Uniform analytic remainders, actual area normalization |
| Prop 10.9 Partial Dirichlet threshold separation | none mapped | (555)–(556) actual rigorous spectral estimates; not certified by #625 |
| Lem 10.10 Strong convergence of transverse eigenspaces | none mapped | Spectral compactness, varying forms, strong H1 convergence and cluster bases |
| Lem 10.11 Local uniform integrability and compactness | none mapped | Actual weighted PEC Maxwell spaces, uniform local compactness under smoothing |
| Thm 10.12 Conditional continuity of vector scattering | #623 selectivity_error_bound | Norm estimate is conditional on convergence; actual scattering existence/compactness/nonthreshold regularity and convergence unmapped |
| Prop 10.13 Trapped modes and bounded-domain exclusion | candidate #677, not counted | Hilbert-space Riesz operator kernel under Hermiticity, then physical realization, exact traces, lead decay and point-spectrum assertions |
| Thm 10.14 Dihedral angle and frozen energy exponent | #623/#626 normal and curvature ingredients | Actual dihedral angle, Mellin spectrum and energy scaling |
| Cor 10.15 Minimum and its order in capped guide | none mapped | Global minimum and quadratic order |
| Thm 10.16 Longitudinal localisation of integral model | none mapped | Laplace asymptotic with logarithmic correction; distinct from vector scattering |
| Thm 10.17 Positive Dirichlet corrector and harmonic duality | none mapped | Existence, finite energy, coefficient positivity, duality |
| Cor 10.18 Fractional term of frozen scalar problem | none mapped | Homothetic rescaling and scalar asymptotic |
| Thm 10.19 Conditional selectivity coefficient | #623 selectivity_error_bound is only a related estimate | Actual Pauli expansion, differentiability and coefficient identity under assumed transmission expansion |
| Cor 10.20 Separation of extremal transmission coefficients | none mapped | Spectral projector derivatives and signed separation |
| Conjecture 10.21 Global fractional Maxwell response and nonvanishing | none; deliberately not certified | Conjecture, no unconditional formal proof or numerical enclosure inferred |
| Prop 10.22 A posteriori nonvanishing test | none mapped | Prove conditional error inequality, distinguish hypothetical certified error budgets from modal pilot |
| Prop 11.1 Hydraulic comparison at equal occupied area | #623 hydraulic_*; #626 deltoid_signed_area_integral; #627 polar_deficit_bound and derivative/integral results; #669 deltoid_arclength | Parametrized integrals verified; assemble actual area/perimeter identification, scaling and complete velocity comparison under hydraulic hypotheses |
| Cor 12.1 Quartic normalization and geodesic amplitude | #623 quartic_potential_bridge; #627 orbit_density_integrable; #625 self-dual period | External normalization and limit inputs, matching definitions and all constants |
| Prop 12.2 Degree-two map of quartic period curves | #613 affine equations, differential and two-point fibres, finite period; #625 actual improper period (614); candidate #674 | Complex homogeneous basepoint/rank proofs pending; projective descent/morphism, smooth projective model, degree and genus via Riemann–Hurwitz not yet certified |
| Prop 12.3 Quartic local form of self-dual crease | #613 exact polynomial jet and scaling; #670 conditional uniform-box estimate; candidate #676 | Actual analytic phase, uniform fifth-order phase and sixth-order crease errors, scaling limit as M→∞ remain |

## Deduplication and remaining work

- #669 imports #626; its 23 dependency declarations are not counted a second time. #670 imports #613; its existing dependency declarations are not counted again. #625 compiles #613 dependencies. The finite period and improper period are complementary steps, not independent certifications of genus one.
- Related algebraic and analytic statements with different names have not been completely deduplicated semantically. The 111 is a module/name inventory only.
- #674, #676 and #677 are separate candidate contributions (4 statements each); they must not be counted before exact-HEAD CI and axiom audit.
- Priorities: actual uniform Taylor remainder (615)–(617); complex projective descent and genus; full continuous Maxwell functional analysis; outstanding numbered statements and every equation; independent combined main-snapshot compilation with exact dependency/axiom inventory and semantic matching. No conjecture or numerical modal result is promoted to a theorem.

## Editorial baseline update — 2026-11-30

The target is now Manuscript_15_20261130_PAGE142.zip (155 pages, 667 numbered equations), not the historical 146-page source above. Exact source SHA256: `3eb3b8ed3a31a94e0928f3cb1fed86bb6fb21a964a977fe5d3713f35adcde346` (15.tex); PDF SHA256: `d78e333a0bfb3941825b2ace6a9a94c9122202f23f75f1570c3d4264cd6aa147`. The current TeX was inspected for the numbered statement inventory: §§9–12 retain 5, 22, 1 and 3 entries respectively, including the conjecture. This confirms inventory continuity only, not unchanged statements or equation numbering. All historical equation-number mappings above require revalidation against this baseline.

| Candidate PR | Exact HEAD | CI evidence | Scope / outstanding |
|---|---|---|---|
| #800 | 1c5cfb6cb56e98ecc73375cbe3a7957b686dd66f | 46438362163 success | Smooth curl Green formula and PEC inclusion; not full Maxwell compactness or scattering |
| #801 | 71f2a61f53477b6d3d9f3ae93ef993aa5efa50fe | 46410786783 and 46410786823 success | Radical normalisation; semantic mapping and cumulative integration pending |
| #802 | 7725fae26dd797894336154e53c0565699092580 | 46473709237 kernel success, gamma gh success, four gamma jobs running at inspection | Projective rational identities; analytic period identification and final Arb enclosure checks pending |

No candidate is counted as integrated evidence. No new theorem closure is asserted. The historical inventory remains preserved for traceability; the 667-equation audit is still open. The current numerical target for #802 is unchanged (3,600,000 working bits, 1,000,001 decimal places); the final assembly must verify exact enclosure and rounding cells, not merely successful individual Gamma jobs.


## Post-merge reconciliation — 2026-12-01

GitHub PR metadata and historical exact-head workflow results rechecked. The candidate table above is retained as historical evidence, not current status.

| PR | Integrated commit | Successful historical workflow runs |
|---|---|---|
| #800 | 4b1bb90bbf92c5e5982b99bc7b3dd365568e582c | 46438362163 |
| #801 | 0fffa54fe19b563294ae6b1bec74523c1e0f05f6 | 46410786783, 46410786823 |
| #802 | 688aa2b52b8484c5606d625902e0d9ac8e7886e6 | 46488013257 (head 85461e8e050a0a48049732fba1a4b98576b48448) |

These are merged PRs, not proof of cumulative compilation. #800 addresses smooth curl Green and minimal PEC inclusion, not physical trace equivalence or Maxwell compactness. #801 concerns the radical normalization and all-order slope/angle transfers; #802 concerns projective point quotient maps and period scale algebra, not scheme morphisms, genus or independent analytic Beta–Gamma/modularity identification. Numerical targets remain 3,600,000 working bits and 1,000,001 fractional decimal places where specified; workflow success alone does not constitute a fresh inspection of the enclosure artifacts. No new semantic closure or declaration count is claimed here. The 667-equation audit remains open.


## Cumulative audit initiated — 2026-12-01

The audit branch is synchronized with main snapshot `46bc9c8e716302e42ad7d4ba6ff4f0bbb544a889` without discarding the historical ledger. Six successful exact-HEAD candidate runs now exist:

| PR | Candidate head | CI run | Scope |
|---|---|---|---|
| #858 | 2ca81a1f6af24a3faae79cc6e4bdeda7d90d08fd | 46622571317 | Beta integrals, not all geometric substitutions |
| #863 | bc31055b2ced3f07f8338cb50c5cf1cd2f439e82 | 46623869684 | Closed minimal PEC curl |
| #865 | 3a23224be33db80d4fc5ef662da4469c012de91f | 46626361313 | Conditional compactness criterion |
| #866 | 3e255b47604713651a6b601a16215717ae28215a | 46626370938 | Arithmetic L-series coefficients, not central value |
| #867 | 116052847756370b5788e226dfc16f0fbd768483 | 46626379348 | Projective point quotient and simple branch roots, not scheme genus |
| #868 | 3bfd38110f12572b85f8180ae6c0c871977ef281 | 46626995061 | Uniform fourth-order kernel estimate |

These candidates are not yet integrated. The cumulative workflow compiles the actual audit HEAD modules and, in a separate job, the six pinned candidates over that base. A manifest records file hashes and exact declaration names. This does not itself certify semantic correspondence to all 667 equations. The equation ledger begins with 667 explicitly unassessed rows; statuses can be advanced only by inspecting the frozen manuscript and recording the exact theorem, hypotheses, proof evidence and applicable numerical enclosure. No green CI is a substitute for this review. No numerical precision is reduced.


## Superseding editorial baseline — SECTION11_COMPLETE (30 November 2026)

Direct inspection of the supplied archive `Manuscript_15_20261130_SECTION11_COMPLETE(1).zip` establishes 171 PDF pages and consecutive numbered equations (1)–(758), with every number appearing once as a displayed equation number in the extracted PDF text. SHA-256: TeX `2ca042ee6614d302562282a82315aa99070e45ff578c5db19a09918108730a20`; PDF `e50991620a07e4ca3b9f4fb70ceafb6bdcba7624269ba923577a0de44b0f862b`; ZIP `0d335dfde3ef79afa2ba51c20f985eba1434f8993d95be90628222be86fa6975`. The old 667-equation ledger remains historical. The active ledger is `M15_20261130_SECTION11_COMPLETE_equation_audit.csv`, with all PDF equation pages and the 98 exact labels of Section 11 (646–743); the remaining labels and semantic mappings are not yet established. The six successful candidate CI results remain useful but not sufficient for closure.

| Section | Equations | Formalization targets |
|---|---|---|
| 11.1 | 646 | Conformal factor and local metric identity |
| 11.2 | 647–653 | Einstein–scalar variation and homogeneous Lorentzian/Euclidean reduction |
| 11.3 | 654–664 | Cubic reduction, discriminant, j-invariant, root and elliptic-integral identification |
| 11.4 | 665–670 | Lemniscatic/equianharmonic integrals, Gamma values, dominated scaling limits |
| 11.5 | 671–677 | Mordell transformation, exact area integrals and contact jet |
| 11.6 | 678–682 | CM kernel, division polynomials, 3-isogeny |
| 11.7 | 683–695 | Primitive Mordell–Tornheim sums, modular identity, Witten zeta |
| 11.8 | 696–709 | Picard–Fuchs exact derivative, hypergeometric periods and connection, Wronskian and asymptotic thresholds; separate Painleve VI comparison |
| 11.9 | 710–723 | Third-kind periods, derivative identities, asymptotic constants and Euclidean excursion bounds |
| 11.10 | 724–727 | Static solution and homogeneous instability; full gravitational Hessian not claimed |
| 11.11 | 728–733 | Periodic Sobolev scalar operator and relative/zeta determinants, including negative and null modes; not the full one-loop gravitational determinant |
| 11.12 | 734–736 | Conformal strip, timelike geodesics, tidal coefficient |
| 11.13 | 737–743 | Hydraulic comparison, revalidate previous work |
| 12 | 744–758 | Revalidate renumbered quartic results |

First cumulative run 46627858317 failed in both jobs before Lean compilation owing to shell heredoc syntax; the workflow is corrected in this revision. All equation-level statuses remain unassessed until proof and assumptions are matched to this exact source. No manuscript file is modified, and no precision target is reduced.
