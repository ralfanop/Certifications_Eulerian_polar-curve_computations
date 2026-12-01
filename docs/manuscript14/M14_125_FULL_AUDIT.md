# Manuscript 14.125 — exact-main full audit, 29 November 2026

## Scope and immutable inputs
- Manuscript PDF SHA256 e38bfb468a556c434528dba6ce2899ff8e2058ef67b6dea49ade10df75cd4e42; TeX SHA256 81e3d727a107bddc64eadf0d1132a8a06fd9701ffb6934fca7016c40a1783031. 101 pages; 337 numbered equations; 84 numbered theorem-like environments (46 theorem/proposition/corollary/lemma results, 14 definitions, 13 remarks, one example, ten expressly open questions).
- Main snapshot 2bde841e2bcc2ce7b30d9e5a28b0f6e2e7f503d2; 207 tracked SpecialImaginaryPoint Lean modules. Separate source compilation at the same immutable HEAD and kernel axiom/type inventory per module, including actual local import closure, not just existing manual #print axioms.
- PR #769 main merge 4da1db2285ef6c54b58cde919ed3aa7b7d1f6b65; post-merge push CI 46272833465 successful, 229 distinct names. Also 46272833569, 46272833468, 46272834137 successful. The typo "109/229" in an old log does not change the exact two 229-name assertions.
- This is an audit, not a declaration of complete formalisation. A kernel-checked implication is not evidence that its extra premises have been discharged.

## Current theorem crosswalk (14.125 numbering)
The listed Lean names are direct source anchors or candidate modules; "historical" means the old certificate is relevant but the new printed proposition needs a clause-by-clause comparison. The module build does not itself prove semantic equivalence.

| Printed result | Lean source / anchor | Boundary |
|---|---|---|
| 2.3 | V14119ActualDominantPole.actual_arc_poles_isLeast, endpoint_poles_exact; V14119DiscriminantMinusEight | Verify Dirichlet L evaluation separately. |
| 2.13 | V14119SpecialValueBridge, EulerianSinhSeries, Section67ScalarCertificate | Compare all special-value-chain links. |
| 2.14 | V14119Cor22ProfileBridge.eulerian_profile_corollary22; V14119TailBound | Actual profile and uniform tail; verify the printed interval. |
| 2.15 | Section67ScalarCertificate.S_eq_two_mul_iff | Direct fixed-point anchor; singular modulus remains a separate classical input. |
| 3.1 | SonineIntegralMoment, SonineEntireInterchange, SonineBesselGlobal, SonineRadialComplex | Check analytic domain and all clauses. |
| 3.3 | Corollary36Analytic, SonineRadialComplex | Check actual radial differential equation and origin regularity. |
| 4.1 | BlochMeasureCertificate.partition_function, partition_special, mean_axial | Compare all partition, magnetisation, variance clauses. |
| 4.2 | Theorem42Certificate.quasiPower_mean, tilt_mean, tilt_variance, descent_mean, descent_variance, ising_factor, ising_field | Historical exact law/factorisation; check quasi-power error and spline statement separately. |
| 4.4 | EulerianLegendreDuality, EulerianLegendreSupport, EulerianLangevinRange, EulerianLegendreOrigin | Direct analytical chain. |
| 4.5 | EulerianLegendreManuscriptRate.manuscriptRate_order_six_bound; EulerianLegendreAnisotropic | Historical full Proposition 4.5 audit 46012323863; local limit only. |
| 4.6 | EulerianSpinThreshold.threshold_exact, critical_unique, subcritical_iff, spin_reference_exact | Direct anchors. |
| 4.7 | EulerianSpinLaw.log_saturation_limit, log_saturation_identity; EulerianSpinCompletion.inverse_left, inverse_right, quantitative_inverse | Direct anchors. |
| 4.8 | EulerianSpinLaw.endpoint_conjugate; EulerianSpinCompletion.classical_endpoint_unbounded, classical_conjugate_diverges | Direct anchors. |
| 4.9 | EulerianSpinLaw.fisher_eq_variance; EulerianSpinCompletion.fisher_length_bound, saturation_distance_bound, saturation_distance_tendsto_zero | One-dimensional Fisher distance. |
| 5.2 | GramCommutationTheorem52.gram_commutes_with_perturbed_legendre; GegenbauerSpectralRealisation | Actual full-domain commutation of graph closure, not merely pointwise. |
| 5.3 | GegenbauerFock.Manuscript14SpecialGramBridge, Section67ScalarCertificate | Compare endpoint and trace clauses. |
| 5.4 | SpheroidalProposition54.spheroidal_joint_eigenbasis; SpheroidalDLMFIdentification.spheroidal_DLMF_identification | **Conditional** DLMF naming on OblateInput c; joint Hilbert basis is proved. |
| 5.6 | V14119Priority3CoisometricFredholm, V14119Priority3UniversalFredholmExistence; Manuscript15.HopfAmbientLaplacian20261124 | Abstract transport and geometric candidate, not yet a verified combined concrete S³ axial L² unitary and spectral-domain identity. |
| 5.7 | Manuscript15.FeffermanRealCover20261124, Manuscript15.FeffermanHopfScalar20261123, Manuscript16.FeffermanDetConjugacy20261124 | Verify identical geometric model and actual wave commutator; no unconditional full M14 match established. |
| 6.2 | Section67ScalarCertificate.hasProd_sinh, hasProd_cosh; V14119Priority3DirichletTrueFredholmSinhBridge.genuine_dirichlet_fredholm_real_square_eq_sinh | Genuine Fredholm on spectral inverse. Differential D/DN identification and relative zeta determinant not established by this theorem. |
| 6.3 | Section67ScalarCertificate.trace_master, trace_tanh, trace_square; V14119Priority3DirichletInverseFredholmDerivativeTrace | Scalar/spectral trace; differential-domain identification distinct. |
| 6.4 | Section67ScalarCertificate.hs2_special | Same scope. |
| 6.5 | V14122Bernoulli, manuscript14_prop65_zeta_bernoulli_arb.py | Historical numerical and finite identities; verify general convergence and equality. |
| 7.1 | Section67ScalarCertificate.hasProd_sinh, hasProd_cosh; V14119Priority3DirichletParityFactors, V14119Priority3ReflectionInterfaceTraces | Actual differential realization and unitary parity-domain split require full comparison. |
| 7.5 | Section74FriedrichsForm, Section74FriedrichsInverse, Section74ConfinementCutoff, Section74HeatMomentLimit.full_moment_limit | Conditional abstract heat limit; concrete magnetic operator, diamagnetic bound and Raymond spectral input not yet demonstrated jointly under printed hypotheses. |
| 7.6 | Section74MagneticHeat, Section74HeatMomentLimit.iteratedDeriv_heat_eq_moment | Depends on full 7.5 identification. |
| 8.1 | Section89Certificate.deck, rE_factor, lift_parity, unique_in_H, actions_agree | Historical; compare winding-number and cover clauses. |
| 8.2 | Section89Certificate.mt_trace, mt_complex, mt_logderiv, mt_companion | Scalar/spectral, not RH. |
| 8.4 | Section89Certificate.tanh_two_Kc, tanh_Kc, Zstar_quadratic, arcsine_moment | Historical. |
| 8.6 | Section89Certificate.U7_factor, U7_zeros, perron_P7; Eq211VieteTail.eq211_weighted_limit, eq211_inner_limit | Eq. (231) exact nine-name audit 46136546436. |
| 8.8 | V14119QuarticE6RealChart, V14119DominantPoleQuarticE6, V14122Krein | Check real normalisation and Morse-basin geometry, not merely polynomial discriminant. |
| 8.9 | Section89Certificate.walk_count, hyper_coeff | Count/Hadamard coefficients; verify full adjacency resolvent. |
| 8.10 | V14122Krein.boost_preserves, symmetry_square, symmetry_conjugation, symmetry_product, special_square, special_angular | Individual algebraic anchors; compare whole geometric statement. |
| 8.11 | V14122Krein.angular_commutator, angular_curvature | Verify full classification and chosen curvature convention. |
| 8.12 | V14122Krein.characteristic_determinant, gram_factorization, gram_positive, indefinite_adjoint | Exact algebraic results; verify all full matrix claims. |
| 8.13 | V14122Krein.numerator_identity, numerator_square, discriminant_scale | Positive spectral equality is not indefinite intertwining. |
| 9.2 | Section89Certificate.Θ_Θ, Θ_antiunitary, Θ_sigma, Θ_no_fixed_ray | Direct spin identities. |
| 9.3 | Section89Certificate.bloch_Θ, bloch_unit; BlochMeasureCertificate.map_bloch_coords, μFS_univ | Verify CP¹ global homeomorphism and intrinsic surface measure, beyond coordinate pushforward. |
| 9.4 | BlochMeasureCertificate.partition_function, partition_special; Section89Certificate | Check complex argument versus real certificate. |
| 9.5 | Section89Certificate.Bril_half, Θ_thermal; Section67ScalarCertificate | Historical. |
| 9.7 | Section89Certificate.deck, actions_agree, S_fixed | Historical; compare each involution. |
| 10.1 | HermiteEulerianSpecial.eulerian_parry_section11_unconditional, ParryThresholds | Historical original theorem, including attributed upstream Lindemann proof. |
| 10.2 | V14119ParryIndexCertificate.index_ceil, greedy_word; V14119ParryUnconditionalX22.parry_remainder_x22 | Actual quotient remainder; verify all printed coefficients, index conventions and domains. |
| 11.1 | EulerianSpinCatalanRemainder.spinCritical_gt_reference_sub_one, spin_exponential_error | Direct bounds. |
| 11.2 | EulerianJacobiPadeIdentification.jacobi_matrix_pade_exact, jacobi_pade_exact; EulerianJacobiResolvent.jacobi_spectralScalar_zero | Positive s parametrisation and zero endpoint certified separately; audit explicit combined s>=0 finite identity. |
| 11.3 | EulerianQuaternionBetaIdentification.quaternionSquareLaw_eq_beta, su2_traceSquare_eq_beta, haarTransform_closed, pade_tendsto_Haar_nonneg, jacobi_tendsto_Haar_nonneg | Exact Borel equality, Haar transform and limit certified. |

## Additional numbered/unnumbered obligations
- Eq. (315) scaled asymptotic of the exact critical coupling, Eq. (332) exact limit of the error divided by the Pisot distance, and the all-pole exhaustion and Padé contact-order/degree claims in §11.2–11.4 require direct declarations or explicitly checked derivations. Do not infer from the 229-name audit.
- Eq. (169)–(172) Möbius/Stirling identity: compare analytic interchange and absolute convergence with actual declarations rather than scalar enclosures.
- Eq. (106) arbitrary Gegenbauer index: historical planar/endpoint checks are not a general proof; search actual ultraspherical measure and gamma-moment libraries.
- Questions 13.1–13.10 are explicitly research questions, not asserted theorems. Q13.9/13.10 include portions addressed by later spin asymptotic results; do not claim a physical interacting-spin theorem or a joint-limit theorem.
- Sections 1, 12 and 14 recapitulate other claims; check them against these references, and distinguish definitions and empirical modelling assumptions from propositions.

## Numerical verification
Historical green jobs checked: 45991670777 (6 Legendre scalars), 46155062256 (48 spin-one outputs), 46151414945 (9 threshold roots), 44086383005 (55 displayed checks), 43921838726 (40 magnetic checks), 44063519406 (48 high moments), 44176801650 (21 seven-loop checks). Historical counts are per run, not unique constants. Replay in this PR: six Legendre cases, eight spin-one cases, nine roots at 3,600,000 working bits; no claim of new results until green. Other older numerical outputs still require an exact equation/table-cell mapping and a replay or immutable artifact audit.

## Exit criterion
All 207 target modules and their local dependency closure recompile on the pinned snapshot; all kernel-exposed theorem/axiom constants in each module pass the allowlist, and types are recorded. Separate fresh numerical results must pass. Even a green aggregate is **not** a full semantic manuscript certificate: each printed clause must map to a theorem with discharged premises, or be explicitly classified as definition, cited external input, numerical enclosure, interpretation, or research question. No mathematical statement is weakened, and no other manuscript is changed.
