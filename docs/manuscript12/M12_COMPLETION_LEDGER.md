# M12 completion ledger — PR 1128

Snapshot: d164d5bafd37dbfbc8724a5d70a7ffe9e55775ca, 9 December 2026.
Work only on m12-krein-exact-contract-20261208. This is an operational
dependency map, not an acceptance certificate or a change to the contracts.
Read the current head and logs on every iteration. Later evidence supersedes
this snapshot. The intended manuscript baseline is the latest spacing-only
revision Manuscript_12_20261209_EQ249_251_COMPLETE (1).zip.

## Execution protocol

- Read this ledger, scripts/m12_seven_ci/targets.json and audit.py, the current
  head and relevant completed logs. Never treat deposited candidates as certified.
- Fix actual diagnostics, then implement a complete independent mathematical
  block. Refetch the blob SHA before writing. Deposit genuine Lean changes
  and verify the commit SHA; avoid overwriting concurrent work. No new CI
  definitions, duplicate jobs, or unnecessary reruns.
- Reuse pinned Mathlib and existing proofs. No sorry, admit, new axioms,
  weakening of hypotheses or conclusions, artificial certificates, classical
  theorem reproofs, modifications to gates, manuscript edits, other branches,
  or merges. Report actual blockers if GitHub writing or proof development
  is impossible. If a relevant CI is running, avoid interfering with it;
  independent progress is acceptable when sound.
- Report certified / compiled but unaudited / deposited candidate / open
  separately. Stop changes if literal acceptance passes; do not treat a
  conditional theorem as unconditional. Keep this ledger current within
  substantive commits if useful.

## Certified anchor

Run 48381654894, WALKS job 148580984260, 19:26:24 UTC:
137/137 audited declarations and
UniformLanczos.Theorem516ExplicitWalksFinal.explicit_walk_coefficients
passed the exact gate. Preserve them. Saddlepoint, profiles, contour,
residual stability, Arb and conditional recurrence are green.
KREIN job 148580983538 failed; METRIC job 148580984043 lacks final module.
FINAL-ACCEPTANCE failed. Seven green, three red, not a completion percentage.

## Dependency graph

G + C + E1/E2/E3 + A1/A2/A3/A4 + GA1/GA2 -> K-FINAL.
E1 -> E2/E3; E1+A1 -> A2 -> A3 -> A4; E3 -> A4.
R1 -> R2/R3 -> R4 -> R-FINAL. R1/R2 and existing finite-rate
premises -> M1 -> M2 -> M3 -> M-FINAL. Metric is conditional on
ProfileConditions and FiniteRate, not on a completed unconditional R-FINAL.
K-FINAL + M-FINAL + R-FINAL + X + all existing checks -> FINAL-ACCEPTANCE.
The graph describes obligations, not a count of CI runs.

## KREIN (UniformLanczos/KreinExactContract.lean)

G — GeodesicStatement, 14 literal clauses. Deposited candidates:
geodesic_algebraic_core, contract_tangent_square,
contract_symmetry_derivative, contract_symmetry_second_derivative,
contract_spectral_reciprocity, contract_scaled_spectral_endpoint,
contract_exponential_cfc, contract_exponential_norm,
contract_geodesic_complete. Latest diagnostics:
- line 300: integer 2 smul vs complex 2 smul; normalize both using
  existing smul/natCast/intCast lemmas or an explicit algebraMap equality,
  not reflexivity between different scalar actions.
- line 361: isGreatest_norm_spectrum unknown despite Isometric import;
  inspect pinned namespace/scoped declaration, or apply IsGreatest.norm_cfc
  to id and cfc_id directly.
- line 408: Nontrivial Op missing; establish H nontrivial via lp.single
  and use the continuous linear endomorphism nontrivial instance or prove
  0 != 1 by evaluating a nonzero canonical vector.
- line 413: beta-reduce (fun x => norm (Real.exp x)) r before rw.
Read newer logs before applying fixes. CFC exponential identification and
reciprocity had no separate diagnostic, not yet certified at this head.

C — CurvatureStatement. Existing contract_curvature_general,
adjacent_bond_double_commutator, contract_curvature_witness,
contract_tangent_nonzero, contract_curvature_complete. Check all three
clauses and audit. No recent diagnostic in this block.

E1 — Actual Eulerian bonds and spectrum. For every M>0 construct actualBond
as Bonds; existing actual_bond_global is for M>=4, so inspect M=1,2,3
and prove bounds separately if needed. Check literal bilateral J including
negative-index and boundary components; do not substitute a unilateral
model without proving the decomposition. Reuse ActualComplexWeightedHilbert20261201
complex_orthonormal, complex_dense_span, complex_unitary_literal,
complex_intertwining, complex_jacobi_apply and actual weight support.
Prove full complex spectrum of J = ofReal '' [-1/2,1/2] and norm 1/2.
If the literal contract is mathematically false for some small M or a
negative-index component, identify a concrete counterexample and stop
rather than changing the contract.

E2 — Exact diagonal metric. Use E1 and the existing parity diagonal
identity, weighted Jacobi unitary and measure integral results. Identify
entry (metric u t) 0 0 with the Laplace transform of actual measure:
(if t=0 then 1 else sinh(t/M)/(t/M))^M. Reuse existing density/convolution
and moment results. Verify actual basis vector and all M>0.

E3 — Transvection spectrum. Use G and E1, CFC spectral mapping for
exp(2(t-v)x), interval endpoints and image including t=v. Prove
realInterval (exp(-abs(t-v))) (exp(abs(t-v))) and radius of symmetry u t * S0.

A1 — PolarBlock. Prove even/odd complementary orthogonal selfadjoint
projections and their S0 eigenspaces. B=O*J*E, J=B+B*, norm B=norm J.
Use existing positive square root and polar decomposition if available.
If not, extend B on range D to its closure and zero on the perpendicular
complement, D=sqrt(B*B). Prove all seven PolarBlock clauses, including
V(Dx) isometric, V vanishing on ker D, V=O*V*E. Do not assert V is globally
unitary. Inspect pinned Mathlib before selecting APIs.

A2 — Angular graph. P=V*tanh(tD) via CFC, P=O*P*E. Prove
exp(tD)+exp(-tD) invertible and the literal product identity. Use
symmetry=exp(tJ)*S0*exp(-tJ) and its fixed space as exp(tJ) applied to
the even eigenspace. Even/odd blocks are cosh(tD) and V*sinh(tD);
establish invertibility on the even subspace and the graph equivalence,
including t=0 and kernel. Use convergent series or CFC identities.

A3 — Angular norm. D positive, norm D=norm B=1/2. CFC norm maximum
and tanh monotonicity; prove tanh(tD) has range in closure of range D,
so V preserves its norm. Derive norm P=tanh(abs(t)/2)<1.

A4 — Angular radius. Combine E3 and A3; prove
(1+norm P)/(1-norm P)=exp(abs(t)) by exact hyperbolic identities.
Assemble AngularStatement with D,V independent of t; then EulerianStatement.

GA1 — Exact Gaussian ratio. For M>0 handle t=0 separately and use
sinh(2t)=2*sinh(t)*cosh(t) to obtain (1/cosh t)^M.

GA2 — Uniform Gaussian log expansion. Analytic removable extension
sinh(x)/x, positive near zero. Reuse matching coefficient results for
log(sinh x/x) at degrees 2,4,6: 1/6, -1/180, 1/2835; odd zero.
Prove actual O(x^8) bound, then x=tau/sqrt M, |tau|<=T, multiply
by M, choose M0 uniformly, K>0, prove error <=K/M^3.
No numerical substitutions for real analytic proof.

K-FINAL — Create UniformLanczos/KreinExactFinal.lean with exact theorem
UniformLanczos.KreinExactFinal.krein_exact :
UniformLanczos.KreinExactContract.FinalStatement.
Assemble G, EulerianStatement, GaussianStatement, C. Print axioms and
let original gate check exact type and dependencies.

## METRIC (UniformLanczos/KreinMetric521Contract.lean)

Existing metric_zero, conditional_recurrence_inputs,
metric_closed_first_average, metric_closed_second_average,
metric_walk_zero_coefficient, metric_conditional_specialization.
The last is a specialization assuming FinalStatement, not its proof.
Target all finite N, all q<N, not only q=0,1,2.

M1 — Summability and coefficient transfer. For each q<N, fixed a>0,t,
bound coefficients of literal product of truncated bondJet polynomials
over closed walks of length 2*l; growth at most exponential times a
fixed-degree polynomial in l for fixed q,a. Factorial dominates.
Show absolute convergence and parity of actual operator exponential
power entries. Identify contour coefficient with series using Cauchy
functional calculus for resolvent jets and justified exchange, including
arbitrary admissible contour and all q. Reuse
ActualInfiniteJetHolomorphy20261208, ActualFrozenHolomorphicDomain20261208,
ActualLocalizedRemainder20261205, actual walk and pair modules.

M2 — Leading Bessel identity. q=0 each walk weight b0^(2*l), count
closed walks binomial(2*l,l), simplify factorial ratio exactly and
transport tsum, yielding literal besselLeading. Include t=0.

M3 — Uniform metric remainder. On compact S in (0,infinity) and
|t|<=T, use actual finite-rate bond profile on enlarged compact window
around j/M. Derive coefficient bounds uniform in a and t; split local
walk lengths / distant tails, use exact finite expansion with uniform
O(M^-N) and factorial tail bound. Justify extension outside window by
actual global bond bound, no unjustified uniformity in l or contour.
Alternatively use certified localized resolvent estimate with uniform
contour bounds and analytic exponential if its hypotheses are actually
discharged. No new assumed rate beyond ProfileConditions and FiniteRate.

M-FINAL — Create UniformLanczos/KreinMetric521Final.lean with
UniformLanczos.KreinMetric521Final.theorem_5_21 :
UniformLanczos.KreinMetric521Contract.FinalStatement.
All three clauses required, no additional hypotheses.

## UNCONDITIONAL 5.16 (Theorem516Contract20261205)

R1 — Common holomorphic extensions and admissible contours for all
finite N and all a>0. Use Theorem516CommonContour20261206:
canonical_admissible_contours, canonical_fixed_contour_on_compact;
inspect realAgreement and analytic extension assumptions, leading b0.
Construct actual f and gamma, not assume AnalyticInputs.

R2 — Analyticity of recursive profiles, summability, reality and
truncated reality. Induction using local fixed contours, nonzero
denominator, contour invariance, differentiability under integral and
the certified holomorphy/summability modules. Existing reflection results
ellipse_contour_real and contour_reality_from_reflection useful.
ActualLocalRecursionUniqueness20261205 supplies fixed-contour uniqueness
only.

R3 — WindowAnalyticData for actual profiles and uniform stability.
Discharge actual compact-window hypotheses (not merely restate them)
using Theorem516ProfileBounds20261206, smooth Freud/seminorm/assembly,
bond Taylor, resolvent defect and ActualUniformAssembly20261205.
Apply existing compact_uniform_transfer to obtain FiniteRate.

R4 — Arbitrary admissible extension/contour uniqueness. Holomorphic
identity on shared real interval and normalized Cauchy/contour invariance
for actual resolvent coefficient, then recursive uniqueness by induction.
Do not equate arbitrary f/g away from their common domain; prove equality
of contour functionals. Check validity with literal ProfileConditions.

R-FINAL — Existing theorem_5_16_conditional (green) takes seven
AnalyticInputs fields and fixes f,gamma. It does NOT prove original
existence or uniqueness across all f,gamma. The final gate explicitly
requires UniformLanczos.Theorem516Final20261205.theorem_5_16 :
UniformLanczos.Theorem516Contract20261205.FinalStatement.
Read actual module status and audit; do not bypass it. If the contract
is inconsistent or requires a substantive change, document and escalate.

## X — whole-manuscript semantic crosswalk

At snapshot docs/manuscript12/M12_FINAL_SEMANTIC_CROSSWALK.json is absent
(GitHub 404). Final audit requires it and runs scripts/m12_verify_final_crosswalk.py.
Read verifier schema and the authoritative manuscript; map actual theorem
statements to certified declarations with correct equivalence and hashes.
Do not fabricate mappings or fill merely syntactic names. If the latest
ZIP is unavailable to the scheduled run, report that exact blocker.
Do not alter verifier. Acceptance also builds whole EG and FixedDegreeLanczos
and runs existing audits. Preserve all exact Arb checks.
