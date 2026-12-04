# Peters et al. (2024) — Consolidated certification scope, 4 December 2026

J. F. Peters, R. Alfano, P. Smith, A. Tozzi and T. Vergili,
*Geometric realizations of homotopic paths over curved surfaces*,
Filomat 38 (2024), 793–802, DOI: 10.2298/FIL2403793P.

This record supersedes the candidate-status descriptions of the corresponding
historical README phases. It distinguishes formal statements from physical or
geometric identifications not supplied in the article. It is not an assertion
that every printed statement holds unconditionally.

## Reproducible evidence

Lean 4.28.0; Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365;
HamSandwich 76202dbbb6610ffcebbccfbf7a56f833a4c2a376 for the
general-dimensional bridge. The accepted standard axioms are propext,
Classical.choice and Quot.sound. Explicit theorem hypotheses are not
additional Lean axioms.

| PR | Verified HEAD | Evidence (GitHub Actions run) | Integration |
|---|---|---|---|
| #1017 | 9e82742205a439470e7ce5ac4e4316fff0787412 | 47305199927 | 21900f6a989c23ec4335b6213c7d3e5b849ed112 |
| #1031 | d9949f1139021ffca2e0139d5942f2e1ad7d4996 | 47334284786, 47334284356 | f6d335d999b2396ceb88a129dacbe30af3dcf1e9 |
| #1032 | 86aca732dcf600076f202e3460b065b8ce5a6ad5 | 47380080878 | f16dda1b51f56c5b8abf1ae700325621b78368d6 |
| #1033 | 6b3179474ed28ed9348c7387d1e205578a6abb18 | 47383644257, base job 145218077756 | c510063837a1c30ad691a16dc3f0e57300d64119 |
| #1024 | 3d85a9c372147ba0820aa9f61f720385cb64445d | 47368392133 (focused) | Pending updated-HEAD cumulative verification, new HEAD 8d72e547ab30148767f81543d2ba57effe530c76 |
| #1030 | e1277bfa972971362378f7d4db5b45b05154a12c | 47368330589 (focused) | Pending updated-HEAD cumulative verification, new HEAD c7e622927ca86cdf4422cf66490a4bbf42427271 |

Base audit #1033 reported PASS: 196 exact declarations; standard axioms only.
This count is the base audit's distinct declaration count, not the number
of original paper theorems or independent discoveries. The two outstanding
modules each have four separately audited declarations. Their integration
and inclusion in the cumulative manifest are still pending. Do not add them
to the permanent base count before successful build and audit. The existing
14 Arb numerical checks are unchanged.

## Article obligations and their precise scope

| Article | Evidence / formal formulation | Scope |
|---|---|---|
| 1.1, 1.4 | BorsukBridge; BorsukUlamTwo; Peters2024.thm_1_4 | Classical Borsuk–Ulam input, article application under stated cover conditions. No new proof of the classical theorem requested or planned. |
| 2.9, 3.1–3.4, 3.8 | Peters2024, SurfaceHomotopy, HomotopyRealization | Sampled continuous path model; 3.3 uses ambient position vectors, not an intrinsic tangent field. |
| 3.5 | HomotopyRealization; PetersApplicationsDim2.thm_3_5_nullhomotopic_dim2 | Under the continuous-map and sampled-path interpretation; image loop null-homotopic. |
| 4.5, 4.8 | Peters2024.lemma_4_5; lemma_4_8_spherical_speed_bound; lemma_4_8_time_position_bound | A path or controlled increments suffice. Density alone does not establish continuity. The paper does not supply a specific dynamical equation proving the bounds. |
| 5.2 | Peters2024.trajectory_projection; lemma_5_2_feynman_family_bound | Actual joint time-position map needs continuity; a finite joint Lipschitz bound suffices. |
| 5.4–5.5 | BorsukUlamTwo.thm_5_4_dim2 and thm_5_5_dim2 | Continuity of the observable is essential; arbitrary-map version of 5.4 is false. |
| 5.6 | FeynmanFreePlancherel; PetersPacketAmplitude; PetersHeatPacketApplication | Free Euclidean-line strong convergence, and rigorous spherical L² packet transition amplitudes. The scalar heat kernel and classical evolution are inputs. This is a corrected smeared formulation, not identification of the printed unsmeared path integral. |
| 5.6, Remark 5.7 | PetersSpecificEndpoints; PetersSphereRotation (focused audits, integration pending) | Explicit nonantipodal endpoints for radial/covariant kernels; existing pointwise Abel limits inherit equality. Actual covariance and existence of the indicated limits are required. |
| Def. 6.1, 6.2–6.3 | WoodhouseContinuity; PetersApplicationsDim2; PetersWoodhouseTrajectory | Exact printed integrand and normalization; a continuous global event assignment xi=x+iy, tau=2+z in sphere coordinates gives a concrete model and radius at least one. The paper does not uniquely specify this assignment. |
| 6.5, Remark 6.6 | BisectionRepairs; Peters56_65Repairs; PetersWoodhouseTrajectory; PetersSpecificEndpoints (pending integration) | Complex contour splitting requires the cumulative curve to reach its chord midpoint. Actual reflected angular integrands admit an equal split; arbitrary complex subarc splitting is false. The specific obstruction uses f(w,bar w,z)=z and endpoints 1 and i. |

## Classical sources and exact remaining limitations

Use Woodhouse (1992), p. 198, as the source for the real alpha-plane incidence
and contour formula. The article uses 1/(2π), whereas the Woodhouse convention
used in Peters56_65Repairs is 1/(2πi); the verified scalar factor is i.
Do not identify the affine real alpha-plane carrier with the spherical
parameter space without specifying a continuous global assignment.

Use Berline–Getzler–Vergne, *Heat Kernels and Dirac Operators* (1992),
Proposition 2.17, Theorem 2.23 and p. 86 for existence/uniqueness/smoothness,
and Proposition 2.33, p. 89 for the self-adjoint realization. Apply them
to the round compact boundaryless sphere, the scalar Laplacian, and
Riemannian area. The normalized heat columns are constructed in Lean
from classical smoothness and nonvanishing of the diagonal; rotation
covariance and evolution commutation remain explicit classical inputs.
Bär–Pfäffle (2008), Theorem 3.5, is a heat-semigroup approximation result,
not an unrestricted real-time pointwise kernel theorem. Hall (2013),
Chapters 9–10, supplies classical self-adjoint and spectral evolution theory.
A continuous integral kernel on a compact sphere would make its operator
Hilbert–Schmidt, hence compact; a unitary on infinite-dimensional L² cannot
be compact. Thus the unregularized real-time kernel cannot be assumed
globally continuous. No further classical theorem is to be re-proved.

The final editorial disposition must preserve the distinctions:
(1) validated original inferences under their stated hypotheses,
(2) validated corrected formulations,
(3) hypotheses not established by the article,
(4) counterexamples to unrestricted statements.
The printed article is not modified by this record.
