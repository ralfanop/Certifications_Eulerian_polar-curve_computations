# M15 v641 — absolute mixed-profile transfer to the global Jost ratios and weighted resolvent

Lean / Mathlib v4.19.0. Successor to v607P, unchanged 641-page manuscript M15_641_Editorial_Revision_8(1).zip. Four semantic rows and all five edition anchors retain source hashes, labels and pages. No manuscript upload or modification. Scope restricted to the spectral/Jost block; other chapters are not edited.

## Mathematical result

The new canonical absolute logarithmic outgoing profile approximation is propagated through the exact moving arc via Picard depth N+2. Its state error is bounded by C/d^2 times ((1/d^2)^(N+1)+ell^(-L-1)) uniformly on that arc; the reconstructed momentum denominator is nonzero and the momentum error is bounded by C/d^3 times the same factor. The joint momentum bound holds on every prescribed finite family of sheets.

On every prescribed finite sheet family, at q=ir with r>0 sufficiently small, both approximate center denominators are at least delta*r in modulus and nonzero. The errors for both actual scalar Jost ratios and the actual weighted-core Green operator are at most C*r*(r^(2*(N+1))+log(1/r)^(-L-1)), for arbitrary independent N,L. The true Wronskian is nonzero; the exact operator is identified a.e. with the actual Green integral and the induced error on each input is bounded by the operator estimate times its weighted norm. The result has no nonresonance or nonexceptional-coupling hypothesis.

Here the actual operator is a continuous linear map from the exponentially weighted L2 space with weight s to the weighted L2 space with weight -s, where s is the previously certified coreWeight(c,R). This is not an unweighted L2 norm statement. The complex coupling c is unrestricted, including c=1/2, and the generator satisfies the prior concrete geometry hypotheses. Every fixed finite set of deck indices is allowed, with a common threshold and constants for the set, including nonprincipal sheets.

## Remaining semantic boundary

A fully separated absolute coefficient array for the nonlinear radial sectors and for the exact global parity centers is not proved by this mixed approximation. The constants may depend on the finite sheet family; fixed-order uniformity over all unbounded windings is not inferred.

The construction retains the exact arc generator and exact center parity bases. A fully separated absolute coefficient array for the nonlinear sectors and the center bases, and fixed-order unweighted uniformity across all unbounded windings, are not proved here.

## Local replay

- 19 named theorems in 6 new proof modules.
- 577 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
