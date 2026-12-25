# M15 v540 — complex Schrödinger realization on maximal distributional H²

Canonical 540-page Rimandi edition, 15.tex SHA-256
feb1208ae71d5fbcdf8dcbc42a7139c831fbf6d44f6c10b2cbf20c0f4716eba3. Lean 4.19.0 / Mathlib v4.19.0.
Stacked on #1334 (both checks passed).

166 distinct named theorems in 9 modules. The compact C¹ derivative graph is
maximal: convolution against compact tests takes weak exponential
eigenvectors to bounded classical exponential eigenfunctions, which vanish
for nonzero real eigenvalue. Orthogonal decomposition then proves maximality,
also when only smooth compact tests are assumed.

Complexification is built on the actual complex L² quotient (not a
stand-in finite dimensional matrix). The complex shifted resolvent is
symmetric, injective, contractive and dense range; its real-shift inverse is
a closed self-adjoint Mathlib LinearPMap. Its exact domain is the usual
distributional H²(R;C) (using complex smooth compact test functions).
The action -ddf+(v-cW)f is identified almost everywhere. The bounded
multipliers, graph-norm comparisons, Green identity, real expectation,
shifted inverse uniqueness and orthogonal even/odd reduction are included.

This closes the earlier partial scope of Eq. (1258) on the concrete normalized
order-two geometry. The full complex operator is nonnegative exactly
at/below the first static Fredholm threshold; above it, a negative expectation
is attained by a domain vector. Five semantic registrations bind exact
manuscript labels, source-line hashes and pages.

The scope is mathematical: no claim about the complete scattering spectrum,
macroscopic stability, or physical realization. All named theorems undergo
a union-of-kernel-dependencies audit allowing only propext, Classical.choice,
Quot.sound; warnings are treated as errors.
