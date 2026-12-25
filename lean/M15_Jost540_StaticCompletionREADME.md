# M15 — static threshold, positive resonance and shifted Jacobi identity

Edition: M15_540_Rimandi(1).zip, 540 pages, 15.tex SHA-256
`feb1208ae71d5fbcdf8dcbc42a7139c831fbf6d44f6c10b2cbf20c0f4716eba3`.
Lean 4.19.0 / Mathlib v4.19.0.

The 11 new proof modules provide 157 separately named theorems. The proof
chain reuses the concrete integral operator and Volterra/minor series from
the predecessor; no determinant-unit equivalence for the concrete kernel
is introduced as an assumption.

- Positive operator pencil: spectral threshold, quantitative norm
  coercivity, subcritical inverse estimates.
- Proposition 11.12 (p. 280): first real determinant zero, bounded resonance,
  and maximal eigenvector; strict positivity of the first resonance via
  the integral kernel and an L2 strict norm argument.
- Analytic trace bound Tr K <= 8 and associated exponential majorants,
  proved using a tangent-line bound on the radius and direct integration.
- Radial ODE and integrating factor are derived from the pointwise
  Volterra solution at every positive radius coordinate.
- General ground-state representation and concrete nonnegative quadratic
  form on compact intervals strictly within the positive half-line.
- Eq. (1315) (p. 281): Jacobi identity and actual shifted trace-log series
  at every regular complex centre; no smallness hypothesis on the base.
- The semantic ledger distinguishes exact conclusions, alternative proofs
  and remaining gaps. In particular the literal inequality (1312), the
  extension through the centre and the closed full-line operator domain
  are not asserted to have been proved here.

All new theorem statements are checked by Lean with warnings as errors.
The enumerated union-of-dependencies axiom audit and CI replay accept only
`propext`, `Classical.choice`, and `Quot.sound`.

This is an analytic certification of the specified mathematical operator,
not evidence for physical realization of a traversable wormhole.
