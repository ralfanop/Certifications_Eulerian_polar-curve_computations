# M15 v641 Chapter 19 — analytic certification batch 2

Canonical source: M15_641_Editorial_Revision_8(2).zip (identical to copy (1)), ZIP SHA-256:
250da69f64913c5adc2347e7be0f5de8ba716cbeea066e1d75aa56dd6f089fbf.
Chapter source (RieszAgnesi.tex) SHA-256:
5aa89e42032b90d652e4fe384be288f61d095d3181cce53bff4e79b3c6397a5f.
The register has 148 entries: 21 named mathematical statements and 127 labeled equations,
pp. 545–573 of this edition. This batch is independent of the first batch PR.

## Scope

* Actual Mathlib Mellin integrals for the Agnesi and lens kernels, including beta-reflection,
  lens convergence and holomorphy, and radial volume Mellin identity via absolute Fubini.
* Absolute summability and integration of Möbius-weighted positive dilations; the actual
  Riesz transform factors into the Mellin integral divided by the Riemann zeta function.
* Transfer of finite orders under doubling, actual leading Laurent limits at an arbitrary
  finite-order zero, canonical Taylor coefficients via iterated derivatives of Mathlib's zeta,
  and identification of adjacent moment leading sums and ratios.
* Theta-series duplication using an explicit bijection of the two lattice parity cosets;
  inversion through Mathlib's two-variable Jacobi theta theorem; actual level-two Fricke
  theta quotient; exact lambda and j values at i sqrt(2).
* Every declaration uses Lean kernel proofs. No new axiom, admitted theorem, or numerical
  assertion is used as a replacement for exact proof. The axiom log is produced locally
  and checked again by CI against the permitted standard axiom set.

## Semantic status

This batch contains 62 theorems and 22 definitions. The 148-row register records
37 new mappings: 14 exact, 6 equivalent certificates, 1 conditional exact,
4 definitions, 2 a.e. definitions, and 10 partial. The other 111 labels are not
newly assessed in this batch.

The separate CSV enumerates all original labels and marks new exact, equivalent,
conditional, definitional, and partial correspondences. It does not purport to represent
the repository-wide state, and it does not count individual Lean declarations as
manuscript propositions.

Endpoint convention: the compact support is represented by Ioc 0 1. Values at the
single endpoint zero do not affect the Mellin integrals.

Still open: the complete complex nonvanishing proof for the lens and volume factors
(sine-pairing and integration by parts); all global pole-exclusivity and analytic-continuation
claims; the full elliptic-K inverse and uniqueness; Jacobi quartic identity as a separate
certificate; mathematical propositions outside these analytic blocks. The first-batch
FLINT/Arb certificates remain separate (nothing in this batch relies on rounded numerical
values). No proof of the Riemann hypothesis is claimed.

## Reproduction

Lean 4.19.0, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
Run `lake env lean M15V641Chapter19AnalyticBatch2.lean` with the pinned Mathlib installation.
See workflow and checksum manifest.
