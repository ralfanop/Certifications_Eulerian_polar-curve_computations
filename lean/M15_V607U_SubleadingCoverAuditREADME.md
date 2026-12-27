# M15 v641 — transverse spatial finite parts and homogeneous cover matching

Lean / Mathlib v4.19.0. Successor to v607T, unchanged 641-page manuscript M15_641_Editorial_Revision_8(2).zip. Four semantic rows and five edition anchors remain pinned. No manuscript uploaded or modified, and no changes to other chapters.

## Mathematical result

The actual second central-coordinate spatial velocity has explicit rank-one coefficient transverseSpatialCoefficient(2j)=2^(2j)/(2j+1)! and vanishes at odd order. Its residual is bounded by C t^(m-4), one radial order sharper than the preceding full-frame estimate. For every m>=3, subtract the exact inward moment of exponent m-1 times the fixed asymptotic second coordinate and factorial coefficient. The residual is O((1+log d)d^(m-3)); normalized by d^(m-2), it is flat to every inverse-log order. The absolute log-polynomial array in that sector is unique. At m=2 the exact critical moment subtraction leaves a unique finite part with residual O(1/d). At every critical log cutoff N>=2, the actual moment is the integral of the canonical polynomial layers plus a finite part given by an absolutely convergent integral, with error O(ell^(1-N)), ell=log d. The actual quadratic central coefficient consequently has a mixed error A/ell^(N-1)+C/exp ell. The logarithmic polynomial primitive is represented as an exact integral.

Exact determinants of the actual central and outgoing homogeneous regular frames equal the global Jost pair, even at zeros of the outgoing value at the matching point. The joint perturbation of the central polynomial and outgoing frame has an explicit bound with the same central constant on every deck translate. For all windings at a common moving radius, the exact outgoing frame gives an error <= C||z||/d 2^-N. On the full regular integer cover, a point-specific certified starting order exists for each nonpolar sheet; a common subsequent refinement m bounds both unnormalized ratios and the projective operator norm error by 2^-m, with the exact core operators. This no longer requires a nonvanishing outgoing scalar at the matching point.

All estimates concern the actual Eulerian geometry under existing LogGeometry hypotheses and arbitrary complex coupling (including c=1/2, n>1). The central arrays do not depend on frequency or deck index.

## Remaining semantic boundary

The first-coordinate nonlinear subordinate sectors and all remaining lower spatial powers have not been separated. Critical log primitives are not yet converted to every explicit monomial finite-part coefficient. No common fixed total radial/log degree or numerical values of geometry-dependent constants are asserted.

The joint perturbation theorem supplies the error for any approximated outgoing frame, but no new independent all-order approximation of that frame uniform over the infinite cover is supplied here. The absolute ratio and operator theorem uses exact outgoing data and sheet-dependent starting degrees, not a single fixed Taylor degree. Genuine poles are excluded; the operator is the previously defined projective operator, not unweighted L2.

## Local replay

- 37 named theorems in 8 new proof modules.
- 633 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
