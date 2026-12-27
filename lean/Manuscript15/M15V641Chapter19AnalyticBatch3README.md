# M15 v641, Chapter 19 — analytic completion batch 3

Canonical manuscript: M15_641_Editorial_Revision_8(2).zip,
SHA-256 250da69f64913c5adc2347e7be0f5de8ba716cbeea066e1d75aa56dd6f089fbf.
Chapter source RieszAgnesi.tex, SHA-256
5aa89e42032b90d652e4fe384be288f61d095d3181cce53bff4e79b3c6397a5f.

Depends on the exact M15V641Chapter19AnalyticBatch2.lean deposited in PR #1375.
This batch imports it; it does not redefine its theorems. The CI workflow
validates the dependency manifest and replays all the source files with
Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

Local result: 79 theorems, 16 definitions and one inductive type; all 96 explicit declarations passed the axiom audit. 26 label correspondences are added or upgraded (17 exact, one exact analytic kernel, one exact regular-point/rational-continuation, one exact imaginary-axis specialization, one conditional exact, two equivalent certificates, and three partial).

## Main results

* For every complex s with Re(s)>0, the actual compact lens Mellin integral is nonzero.
  Two integrations by parts give s^2 H(s)=1/2−integral(u^s q(u) du), where
  q(u)=2(1−u)/(1+u)^3; its weighted integral has norm strictly less than 1/2.
  This is a proof of the asserted nonvanishing, alternative to the manuscript's
  half-period sine-pairing proof. Every real weight b≥0 gives a nonzero volume Mellin factor.
* The three geometrical kernels are analytic and nonzero in the common strip.
  The actual Riesz integral equals the quotient initially, and the continuation
  is meromorphic on 0<Re(z)<1. All poles there are precisely at half of the
  nontrivial zeta zeros and with their exact finite multiplicities; a simple
  residue is represented by the stated Laurent limit. The analytic continuation
  at z=1/2 is restored explicitly and has a simple zero there. The
  pole-line equivalence is stated using Mathlib's actual RiemannHypothesis.
* For real radial weights b≥0, the nonvanishing, meromorphic order, actual
  coefficients, consecutive-moment ratio, inverse reconstruction and exact
  derivative recovery follow. The signed circular defect and equivalence are
  proved for the actual quotient of Laurent coefficients, not simply the
  rational proxy. In particular, the RH circle equivalence uses the
  actual zeta function, and zeta's finite order at every non-pole is proved.
* Closed annular-volume endpoint convention: restore u=0 for pointwise
  geometric identities. The closed integral kernel agrees with the earlier
  kernel at every positive u, vanishes for u>1, and has the explicit logarithmic
  formula. The adjacent weighted moments and their quadratic specialization
  are exact. The 3D cylindrical-volume identification is not newly proved here.
* Jacobi theta2 duplication via a shifted parity coset, Jacobi quartic,
  ordinary inversion of lambda and j, and the Fricke quotient in actual
  theta constants. On the positive imaginary axis the positive radius
  parametrization lambda(iy)=u² yields the exact dual radius, and the
  Fricke fixed point on that axis is uniquely i sqrt(2).

## Semantic register and limitations

The 148-row CSV records the original chapter labels (21 named statements and
127 equations) and retains the previous batch status. The current statuses
are separate: a proof of an exact formula is not counted as a proof of every
argument around that formula. The register is not an estimate of repository-wide
coverage. The elliptic-integral K inverse, its existence and uniqueness, the
Mertens/Abel growth equivalences, the sine-pairing derivation itself, the
geometric 3D volume bridge, and other unassessed statements are not claimed
complete. The conditional positive-axis Fricke theorem is explicit about its
parameter hypothesis. Numerical FLINT/Arb certificates belong to batch 1;
no new numerical precision or RH proof is claimed here.

## Reproducing

The source files contain individual #print axioms declarations. Build the
dependency module, then process the new modules in the workflow order.
Permitted axioms: propext, Classical.choice, Quot.sound only; no sorryAx,
custom axioms or admitted proofs. See local audit logs and SHA-256 manifest.
