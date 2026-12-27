# M15 v641, Chapter 19 — analytic completion batch 4

Canonical archive: M15_641_Editorial_Revision_8(2).zip, SHA-256
250da69f64913c5adc2347e7be0f5de8ba716cbeea066e1d75aa56dd6f089fbf.
Chapter source RieszAgnesi.tex, SHA-256
5aa89e42032b90d652e4fe384be288f61d095d3181cce53bff4e79b3c6397a5f.

Toolchain Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
Depends on the exact analytic batch 2 (#1375) and batch 3 (#1377),
including the actual Möbius kernel series, zeta continuation, radial integral,
theta duplication, quartic identity, and Fricke theta transformation.
The CI workflow checks the previous manifests and replays those source files
before checking batch 4.

Local result: 120 theorems and 20 definitions, 140 of 140 explicit declarations audited successfully. All six exact sources compile locally; no sorry, admit or sorryAx is present. Every reported dependency belongs to the standard Lean axiom set (propext, Classical.choice, Quot.sound).

## Principal exact results

* For all three geometric kernels, convergence of the actual arithmetic
  series on the positive real axis, a uniform O(X) bound at zero,
  measurability and local integrability. If its stated growth bound holds at
  infinity for every epsilon>0, the actual Mellin integral is analytic in the
  extended strip 1/4<Re(z)<1. Multiplication by the regularized zeta at 2z,
  and analytic continuation of the identity on the original strip, preclude
  every zero with 1/2<Re(s)<1. The zeta functional equation then proves
  Mathlib's RiemannHypothesis from any of the three individual bounds.
  No external nonvanishing or integrability assumption is added to the
  endpoint theorem.
* The complete elliptic integral K is defined using the actual interval
  integral with the modulus (not the parameter) convention. Prove positivity,
  continuity, strict increase, divergence at modulus one via an explicit
  logarithmic lower bound, K(0)=pi/2, and the strict decrease and bijectivity
  of the complementary ratio K(sqrt(1-k²))/K(k) onto the positive real ray.
* On the positive imaginary ray, the actual theta lattice sums are positive,
  and their squared ratio is strictly decreasing, continuous and bijective
  onto (0,1). Establish inversion and duplication and exponential decay.
  The actual theta-defined lambda takes every value k² for exactly one
  positive imaginary parameter.
* Derive the ascending Landen identity K(2 sqrt(k)/(1+k))=(1+k)K(k)
  directly by the angle transformation and the change-of-variables theorem.
  Combine this with theta duplication and the limits at infinity to obtain
  K(u(y))=(pi/2) theta3(iy)², where u(y)=theta2(iy)²/theta3(iy)².
  Theta inversion gives K(sqrt(1-u(y)²))/K(u(y))=y. Hence the manuscript's
  actual elliptic inverse agrees with the modular lambda, without assuming
  an elliptic-theta bridge. The Fricke map identifies the dual radius and
  sends the real complementary ratio y to 2/y.
* The annulus is the measurable subset of the Euclidean complex plane times
  the real axial coordinate described by the actual lens thickness. Fubini,
  polar change of variables, and v=(r/a)² give its normalized three-dimensional
  Lebesgue volume. The logarithmic expression holds at every u in [0,1],
  including u=0, and the volume is zero for u>1. On positive arguments it
  coincides with the volume kernel of the actual arithmetic series. The
  identification with the prior Eulerian-hull limit is a separate earlier
  chapter issue.

## Semantic scope and remaining obligations

The CSV preserves all 148 original labels (21 statements and 127 equations).
The current batch maps 15 label rows (new or upgraded), not 15 newly completed
manuscript theorems: 10 are newly mapped and 5 upgrade earlier rows. Across the four
registers, 84 of 148 labels have at least one documented mapping, not
necessarily full certification; 64 have not been assessed in these registers. Distinguish exact, one-direction, partial, and convergence
certificates; previous batches retain their separate statuses. This is not
an exhaustive audit of all pre-existing repository pull requests.

The forward implication from RH to the three growth bounds, involving
Littlewood's Mertens criterion and Abel partial summation, is not certified
by this batch. The full moment-exponent domain/dual-root identification and
Lehmer S2 series bridge require separate formalization; the earlier hull limit
is not reproved. No proof of RH is asserted. No new numerical Arb run was
necessary for these symbolic lemmas; previous numerical evidence is unchanged.
