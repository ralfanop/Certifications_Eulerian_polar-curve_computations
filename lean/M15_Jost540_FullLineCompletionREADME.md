# M15 — full-line static resonance and literal node inequalities

Edition: M15_540_Rimandi(1).zip, 540 pages, 15.tex SHA-256
feb1208ae71d5fbcdf8dcbc42a7139c831fbf6d44f6c10b2cbf20c0f4716eba3.
Lean 4.19.0 / Mathlib v4.19.0.

10 new modules and 133 named theorems; this block reuses the static
threshold, positive resonance and actual Volterra operator of the
preceding PR. The principal results are:

- Global reflection theorem for normed real vector spaces; every complex
  coupling has a regular even radial solution, with its ODE proved at
  the centre and on the entire real line.
- Proposition 11.12 and (1310): the first Fredholm resonance is the
  exact threshold for nonnegative whole-line C1 compact-test forms, for
  both real and complex-valued tests. Above it, an explicit C1 compact
  cutoff produces a strictly negative form. The variational proof is
  general for continuous potentials, positive weights and a bounded
  positive zero-energy solution.
- Eq. (1312): both inequalities are proved for the concrete bounded
  resonance, including integrability of the derivative squared, the
  vanishing boundary term, and the strict node moment bound. A wholly
  analytic alternative yields an upper bound 99/100 using the levels
  h'=1/2 and h'=1, rather than the manuscript's pointwise x<r argument.
  A backward uniqueness lemma from vanishing Cauchy data closes the
  no-node contradiction for every real coupling in [0,1/2].

The open scope is the Sobolev closed-form and unbounded self-adjoint
Schrödinger operator domain; the pointwise auxiliary comparison x<r
is not certified by this block. The strict integral conclusion does
not rely on it. No inference about physical realization is made.

All listed declarations are compiled with warnings as errors. The audit
allows only propext, Classical.choice and Quot.sound in their union of
kernel dependencies. The ledger identifies manuscript labels, page and
source-line hashes, with verified scope and remaining gaps.
