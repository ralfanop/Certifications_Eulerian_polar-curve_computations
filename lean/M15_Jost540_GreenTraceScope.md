# M15 v540 — first operator trace equals the first integral minor

Canonical edition: `M15_540_Equazioni.zip` (540 pages).
The exact archive and 15.tex SHA-256, equation numbers, source lines, and
label-line hashes are in GreenTraceEdition.json. The determinant equation
is now (1301), p. 278. No manuscript content was changed or uploaded.

## Checked results

- Trace of a product of two Hilbert–Schmidt factors via arbitrary-index
  Hilbert bases, using absolute double summability and Parseval.
- Countability of orthonormal families in separable Hilbert spaces.
- For actual square-integrable kernels A and C, the trace of
  A C* is the integral of A(x,y) times conjugate C(x,y).
- Nuclear diagonal summability and trace cyclicity, proved using the
  rank-one presentations, rather than postulated.
- The outgoing Green operator (rank one plus the two actual triangular
  tail products) has trace equal to the integral of its kernel diagonal.
- The diagonal trace formula remains valid after multiplication by any
  bounded strongly measurable complex weight. The weighted factors are
  constructed as L2 kernels.
- With the exact Eulerian measure and coupling multiplier, for every
  real sigma and complex z, the actual trace of G0 M_sigma(z) equals
  fullFredholmTerm 0 (the order-one integral minor); it also equals
  the Lebesgue integral of (i/2)(v - sigma z W).

The local audit checks 21 named new theorems, with the 51-module source
closure; only Lean's standard axioms propext, Quot.sound and
Classical.choice occur. The predecessor source manifests are unchanged.

## Remaining work

The first trace is not the all-order determinant identity. For n >= 2,
the cyclic n-fold kernel integrals must still be identified with operator
power traces, followed by the combinatorial cycle expansion and analytic
identification of the determinant with the already verified minor series.
The physical ODE, Wronskian and transmission identities remain outside
this block. Equation (1301) is consequently marked partial, not certified
in full. No claim about physical realization of a traversable wormhole
follows from these analytic equalities alone.
