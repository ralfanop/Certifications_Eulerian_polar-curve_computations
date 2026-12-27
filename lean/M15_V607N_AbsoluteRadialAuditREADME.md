# M15 v639 — absolute principal radial sectors, global transfer and sheet uniformity obstruction

Lean / Mathlib v4.19.0. Successor to v607M, pinned to the unchanged 639-page manuscript M15_639_Riemann_Fricke.zip. Five semantic anchors retain their exact source hashes, labels and page numbers. No manuscript upload or modification.

## Absolute principal outgoing radial coefficients

For each radial index j and scaled coordinate s >= 1, the genuine principal ray Volterra coefficient is exactly the value of a fixed-domain recursion with source logPotentialProfile(ell+log v). Taylor expansion of the analytic three-input germ gives finite polynomials. The polynomial Volterra recursion commutes with truncation: for a layer m, every germ cutoff greater than m gives the same polynomial in log ell, of degree at most m. Higher polynomial terms are o(ell^-N) above layer N. Combining the weighted source remainder with the exact Volterra coefficient stability theorem gives an o(ell^-N) remainder for every N, not only a big-O bound. Uniqueness therefore identifies an absolute, frequency-independent coefficient family for every actual principal radial sector. This is a sector-by-sector result, not an inference of exponentially small radial terms from logarithmic uniqueness.

At c=1/2 the homogeneity of the exact radial coefficients implies that layers below 2(j+1) vanish. The layer at 2(j+1) is the constant (2 n k)^(2(j+1)) halfBeta^(j+1) universalRadialCoefficient(j,s). No unstated assumption of nonvanishing of the universal coefficient is made.

## Transfer to actual global projective quantities

The principal endpoint uses the sum over j=0,...,N of d^(-2j) times the canonical polynomial log-layer sum through L. Its error is bounded by E d^(-2N-2) plus the sector-weighted sum of d^(-2j) ell^(-L); the simpler bound uses (N+1) ell^(-L). The actual outgoing momentum error gains d^(-3). The exact parity transfer propagates this into both reciprocal global Jost ratios and the bounded-core projective resolvent in operator norm, with error at most K [E d^(-2N-2)+(N+1) ell^(-L)]/d, for K independent of the truncation orders. Exact and approximate denominator protection follows from previously established finite-sheet estimates and the mixed remainder, not an assumed nonzero approximate determinant.

## Joint sheet/order window and genuine obstruction

The existing actual nonprincipal ray/connector radial approximants with canonical inner finite parts satisfy an explicit unit-constant error d^(-2s-1) for all indices |i|,|j| <= W(r), all s <= W(r), eventually as r tends to zero. Here W(r) tends to infinity and is capped by the slow-sheet logarithmic scale. The same window protects denominators and normalized jump errors and bounds the relative log displacement. It is cofinal, not the entire deck group at a fixed nonzero r.

For any fixed radial parameter r and any finite E, there is a positive integer N such that at least one of the two normalized jump errors relative to its nonzero linear winding coefficient exceeds E. This follows from the exact inequality norm(B/A) norm(A/B) <= 1, including Lean's total-division convention at zeros: if both errors were bounded, then both norms would exceed 1 for large enough N. The actual nonzero jump coefficients are already certified for c != 1/2 or n > 1. Hence simultaneous unweighted all-integer control of those normalized linear jump errors is false. The proof does not rule out all possible weighted/resummed formulations.

## Remaining semantic boundary

Nonprincipal outgoing radial sectors still use the actual cutoff-dependent integrals and connector kernel of the previous stage. Extracting their absolute log layers, and fully separating the global inner and outer radial scales, remains necessary. The simultaneous unweighted all-integer normalized linear jump bound is now proved impossible for nonzero jump coefficients.

A fully absolute monomial coefficient array for the global ratios and bounded-core resolvent is not yet established: the principal transfer retains exact inner parity functions, and nonprincipal outer coefficients remain cutoff dependent. Uniformity over the entire deck group at fixed radius requires a different, weighted or resummed formulation; the simultaneous normalized linear-winding absolute error bound cannot hold.

All five semantic rows remain partial. This package does not claim full manuscript closure or uniformity of an unspecified globally resummed expansion.

## Local replay

- 35 named theorems in 9 new proof modules.
- 545 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
