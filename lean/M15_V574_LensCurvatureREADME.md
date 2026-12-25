# M15: broken stick, rotated lens and curvature/harmonic measure

Canonical edition: `M15_540_Rimandi-2.zip`, 574 pages, 25 December 2026.
The source hashes and exact references are in the edition manifest. The
new numbered Remark 17.24 is on p. 505. Proposition 17.27 is on p. 508.
No TeX or PDF source is changed here.

## Kernel-checked results

Four modules introduce 141 named theorems (not 141 manuscript statements).
They prove the uniform broken-stick distribution formula and mean ratio;
the piecewise lens envelope and the exact cylindrical radial integral, with
its exact uniform half-height error for arbitrary admissible Eulerian order;
the global curvature/harmonic density rigidity by a first integral; and
the order-one improper harmonic and curvature integrals, normalized
arctangent flux, reciprocal identity and Agnesi profile.

The curvature equivalence has positive radius, the throat initial
conditions, twice differentiability (with continuous second derivative),
integrable radial weights and positive total masses as hypotheses. The
proof does not assert a geometric tensor identity without first specifying
the radial scalar curvature expression. It does not assert a physical
wormhole stability, quantum source, or transmission result.

## Semantic boundaries

The CSV registers 12 exact or partial correspondences, each with an
explicit scope and remaining gap. The scalar radial volume formulas do
not themselves establish the geometric cylindrical change of variables.
The raw Eulerian histogram deficit and its scaled asymptotic, the entropy
and Catalan identities in Remark 17.24, the independent curvature-tensor
and Green-function derivations, and the full static spectral threshold
remain outside this batch. No finite tests replace a parametric theorem.

All 46 inherited semantic rows (27 distinct labels) have exact matching
statement hashes in the new edition. The prior scopes and gaps are carried
forward, not upgraded by relocation.

## Reproduction

Lean 4.19.0, Mathlib v4.19.0. The dedicated workflow checks SHA-256
source hashes, obtains the pinned Mathlib cache, recompiles every module
with warnings as errors, and checks the union of the declared theorem
axiom sets using Lean's CollectAxioms. No additional axioms, sorryAx,
or admitted proofs are permitted.
