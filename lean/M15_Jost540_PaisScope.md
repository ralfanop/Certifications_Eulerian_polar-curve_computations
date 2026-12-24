# M15 540-page edition: concrete Volterra / integral-minor Jost–Pais identity

Canonical archive: `M15_540_Fig2_35_36_37(1).zip`, SHA-256 `8dc9c51db67cceae3c34dc92234c385f0375d33753663ea65b1b56d46770278e`.
Canonical 15.tex SHA-256 `3515b0d4604d67e6a5656b6fdadb0c04a538bbfb9056f01830500a9bbec8961e`. The exact new equation numbers and individual label-line hashes are in PaisEdition.json. No manuscript file was modified or uploaded.

## Verified scope
- All strict product-measure order chambers, with collisions annihilating the minor. Factorial normalization and absolute convergence on the full line, every order.
- Continuous gap kernel, exact path integrals for the actual recursively defined Volterra iterates, Fubini and interchange of the infinite sum and integral.
- The convergent Volterra solution solves its equation; is measurable, bounded, unique among bounded strongly measurable solutions and normalized to 1 at +infinity.
- The incoming amplitude agrees with the full integral-minor determinant series **for every complex z**, with the exact Eulerian v−σzW and the actual weighted measure. The weighted and Lebesgue forms are linked without a hypothesis identifying the potentials.
- Plane-wave conjugation splits G0 into the constant rank-one kernel minus the gap kernel. This is a kernel identity, not a determinant identity.
- The geometric Volterra operator at (1263) is a different operator, and is not marked certified by this result.

## Outstanding analytic gap
The ordinary integral-minor series is not yet identified in Lean with the trace-class Hilbert-operator determinant or the local absolute trace-log from the preceding PR. The differential-equation/physical Wronskian (f(0)f'(0)/i) and transmission identities and entire dependence of the determinant have not been proved here. The full manuscript Jost–Pais statement (1291) therefore stays partial; neither (1303) nor Proposition 11.13 is promoted to fully certified on the strength of this new block. This avoids a circular assumed determinant identity.
