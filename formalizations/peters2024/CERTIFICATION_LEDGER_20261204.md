# Peters et al. (2024) — consolidation ledger, 4 December 2026

J. F. Peters, R. Alfano, P. Smith, A. Tozzi, T. Vergili, *Geometric realizations of homotopic paths over curved surfaces*, Filomat 38 (2024), 793–802, doi:10.2298/FIL2403793P.

## Current verified baseline

Lean 4.28.0; Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365; HamSandwich 76202dbbb6610ffcebbccfbf7a56f833a4c2a376. The most recent integrated audited baseline is main commit c510063837a1c30ad691a16dc3f0e57300d64119 (PR #1033). On its PR HEAD 6b3179474ed28ed9348c7387d1e205578a6abb18 the cumulative workflow 47383644257 recorded PASS: 196 exact declarations in base job 145218077756 and PASS: 12 exact declarations in bridge job 145218078160. Only propext, Classical.choice and Quot.sound are allowed. These are audit counts, not counts of independent new mathematical results.

| PR | Audited HEAD | Scope | Merge |
|---|---|---|---|
| #1017 | 9e82742205a439470e7ce5ac4e4316fff0787412 | 12 free-line Plancherel declarations | 21900f6a989c23ec4335b6213c7d3e5b849ed112 |
| #1031 | d9949f1139021ffca2e0139d5942f2e1ad7d4996 | 4 packet-amplitude declarations | f6d335d999b2396ceb88a129dacbe30af3dcf1e9 |
| #1032 | 86aca732dcf600076f202e3460b065b8ce5a6ad5 | 6 heat-packet application declarations | f16dda1b51f56c5b8abf1ae700325621b78368d6 |
| #1033 | 6b3179474ed28ed9348c7387d1e205578a6abb18 | 11 Woodhouse/trajectory declarations | c510063837a1c30ad691a16dc3f0e57300d64119 |

## Integrated endpoint modules

The two branches are synchronized to the baseline above without modifying the underlying previously audited source blobs. Prior focused successes do not substitute for the exact new HEAD audits.

| PR | Synchronized HEAD | Focused workflow | Cumulative workflow |
|---|---|---|---|
| #1024 | 8d72e547ab30148767f81543d2ba57effe530c76 | 47386812991 | 47386812936 |
| #1030 | c7e622927ca86cdf4422cf66490a4bbf42427271 | 47386854013 | 47386853936 |

Both focused and cumulative workflows passed on the synchronized HEADs above. Merge commits: #1024 c76d1a88a582a41b63bd2dac3976ac7ad58e81e4; #1030 f3bc49046798a91b345508149f930007df643090. This consolidation registers both modules in Lake, the cumulative workflow and audit_ci.py. Expected base declaration count: 204 (196+8), to be measured, not pre-certified. Retain the separate bridge count. No new independent classical-theorem proof or specialized workflow is needed.

## Scope of article certification

| Article reference | Verified mathematical interpretation | Remaining limitation |
|---|---|---|
| 1.1, 1.4 | Classical Borsuk–Ulam imported via existing bridge; applications audited | No new classical proof requested. |
| 2.9, 3.1–3.5, 3.8 | Sampled paths, relative homotopy, antipodal loops, position vectors | Sampled position vector is not automatically a tangent field. |
| 4.5, 4.8, 5.2 | Continuous path and projection models; explicit finite speed and joint increment bounds (#1033) | Density alone is insufficient; article gives no physical evolution law implying these bounds. |
| 5.4–5.5 | Antipodal equality for continuous observables | Unrestricted arbitrary-map claim is false. |
| 5.6 | Free-line Abel/Plancherel model, genuine L² packet amplitudes, normalized classical heat columns and rotation covariance under explicit hypotheses (#1017, #1031, #1032) | Not a pointwise unsmeared real-time kernel proof on arbitrary curved surfaces. Actual Hamiltonian and its symmetry must be specified. |
| Def. 6.1, 6.2–6.3 | Actual unit-circle integral; explicit continuous model xi=x+iy, tau=2+z on S², radius >=1, antipodal/path application (#1033) | Model is a chosen global affine assignment, not a uniquely prescribed parametrization or identification of S² with the real alpha-plane space. |
| 6.5 and Remark 6.6 | Equal reflected angular subarcs under symmetry of the pulled-back integrand (#1033); earlier midpoint criterion and scalar/collinear repairs | General complex subarc bisection is not implied by continuity or equal lengths. The precise Woodhouse counterexample in #1024 is integrated. |

## Classical inputs and no-duplication policy

Use existing Mathlib and published results, not independent reconstructions of established theorems. In particular Borsuk–Ulam, Plancherel, the spectral theorem, Stone's theorem, heat-kernel existence and self-adjointness are classical inputs. Previously merged historical formalizations are retained; do not repeat them.

Berline–Getzler–Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, Proposition 2.17, Theorem 2.23 and p. 86 (heat-kernel existence, uniqueness and regularity), Proposition 2.33, p. 89 (self-adjoint closure). Hall, *Quantum Theory for Mathematicians*, Springer, 2013, Ch. 10 (spectral theory and Stone), Ch. 20 (Feynman path integrals). Bär–Pfäffle, *Path Integrals on Manifolds by Finite Dimensional Approximation*, J. reine angew. Math. 625 (2008), 29–57, Theorem 3.5 (heat-semigroup approximation, not pointwise real-time propagation). Woodhouse (1992), p. 198, classical contour and incidence formulas as referenced by the article.

This register is a scope and evidence record, not a claim that every printed assertion is unconditionally true. No additional numerical certification is asserted; the prior fourteen Arb checks remain unchanged.

## Completion gate

All relevant jobs must pass on the exact HEAD, with the enumerated declarations and standard-axiom checks. If a required premise cannot be derived from the actual model, retain it explicitly. Do not open duplicate or classical-theorem PRs merely to increase throughput.
