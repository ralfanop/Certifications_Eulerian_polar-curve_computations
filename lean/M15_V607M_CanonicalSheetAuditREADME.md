# M15 v639 — canonical coefficients and nonprincipal outer matching

Lean / Mathlib v4.19.0. Successor to v607L, pinned to the unchanged 639-page manuscript M15_639_Riemann_Fricke.zip. Five semantic anchors retain their original exact source hashes, labels and page numbers. No manuscript upload or modification.

## Deterministic spatial finite parts

The model for the m-th exact spatial Taylor coefficient, at precision p, is now a deterministic recursion rather than an existential choice. It starts at the constant v; at the next stage use the previous model at precision p+3 and the zero-energy kernel approximant at depth p+3m+1. The subtraction constant is the actual coefficient at 1 plus the absolutely integrable difference of drivers integrated over (1,infinity). The resulting error is O(t^-p); two precisions give models that differ by O(t^-min(p,q)). The constant is unique for a fixed driver. These canonical models are propagated to the moving endpoint at d=1/r with independent Taylor, inner radial and Volterra truncations.

## Canonical inverse-log / iterated-log coefficients on each complex ray

For a fixed shift y, compose the rational proper-distance potential germ with u -> u/(1+i y u), and then with the analytic two-scale inverse generator germ. At ell=log d, its inputs are (1/ell, log(ell)/ell). The actual complex proper-distance scaled potential differs from the germ by a log-flat term. Taylor truncation at order N gives an o(ell^-N) remainder. Expanding multilinear maps over finite subsets identifies a frequency-independent polynomial of degree <= m in log(ell) for every inverse-log layer m. The layer polynomials are unique: if two families approximate a function to o(ell^-N) for every N, induction on N reduces their difference to a polynomial in log(ell) tending to zero, which must be the zero polynomial by its leading-coefficient limit. In the exceptional case c=1/2, the first two layers vanish; the order-two layer equals (2 n k)^2 halfBeta, nonzero for n>1, independently of the fixed shift.

## Nonprincipal outgoing connector

Let S,U be the actual modulated position and momentum from the moving ray. In the vertical connector let E=exp(2rD), F=E^-1. The exact projectively normalized interaction state is ((S-U/2)/S(y0), F U/S(y0)). Its derivative is the small linear interaction kernel with D_1=J V/r, applied to the state: (-D_1/2,D_1 F) times (X+E Y/2). The actual kernel is O(d^-2) uniformly along the connector for each fixed winding. Oriented Volterra iteration has error bounded by twice the seed error plus 2 A (K/d^2)^J. The seed is obtained from the actual ray Riccati series; after N radial layers its error is O(d^(-2N-4)). Recover S,U exactly from the interaction state and protect the projective denominator by perturbation. The resulting real-endpoint momentum at depths N=s,J=s+1 has error O(d^(-2s-3)) for every s. This applies without dividing by the generic leading tail coefficient, including exceptional coupling.

## Global transfer

The canonical inner parity approximation and transported outer momentum give the two normalized Jost determinants with arbitrary radial accuracy. Using finite sheet families, the exact denominators are bounded below by delta/d, even in simple resonant cases. The two-denominator stability theorem consequently gives O(d^(-2s-2)) errors for both global ratios and the bounded-core projective resolvent in operator norm at the stated selected depths. The result is uniform over any prescribed finite sheet set, with constants and thresholds allowed to depend on it.

## Semantic boundary

The absolute scalar log layers are identified for the potential, not yet for all nonprincipal outgoing radial coefficient functions. Those functions and the connector kernel retain dependence on the moving cutoff; exact radial sectors cannot be identified from a log-flat remainder. Deterministic inner finite parts are canonical in the specified subtraction scheme, not a full absolute monomial coefficient array. Uniformity over unbounded winding integers remains unproved.

Full absolute frequency-independent radial, inverse-log and iterated-log coefficients of the global Jost ratios and resolvent, with logarithmic expansions within the nonprincipal outgoing radial sectors, are not established. The radial approximants use actual cutoff-dependent integral coefficients and exact connector kernels; no joint all-integer winding bound is claimed.

The distinction is mathematical: a nonzero radial exponential exp(-a ell), a>0, is flat at every inverse-log order, and adding it does not change the unique inverse-log layers. Thus uniqueness of logarithmic layers alone cannot determine radial sectors. Five semantic rows remain partial.

## Local replay

The predecessor replay timeout in M15_V607L_ActualBridge is repaired by a direct comparison of the finite Taylor seed and an increased heartbeat budget; the mathematical statement is unchanged.

- 60 named theorems in 14 new proof modules.
- 535 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
