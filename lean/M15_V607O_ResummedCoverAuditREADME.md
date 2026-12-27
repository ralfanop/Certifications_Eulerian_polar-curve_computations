# M15 v639 — absolute deck coefficients and adaptive resummation

Lean / Mathlib v4.19.0. Successor to v607N, pinned to the unchanged 639-page manuscript M15_639_Riemann_Fricke.zip. Five semantic anchors retain their exact source hashes, labels and page numbers. No manuscript upload or modification.

## Exact fixed-domain outgoing ray and absolute leading terms

The complex distance coordinate, relative Jacobian, scaled potential, causal kernel and weight are defined on a common half-line by the real proper-distance dilation. The actual radial coefficients agree exactly with the transformed quadratic Volterra coefficients. For each fixed integer deck index, the scaled distance converges to s, the relative Jacobian to 1, and the scaled potential to inverseFourth. Dominated convergence, with a uniform integrable weight majorant and Catalan bounds, propagates these limits through every nonlinear radial sector. The coefficient at index i is inverseFourth^(i+1) universalRadialCoefficient(i,s). At c=1/2 the source must be multiplied by x^2; the exceptional sector multiplied by ell^(2(i+1)) converges to (2 n k)^(2(i+1)) halfBeta^(i+1) universalRadialCoefficient(i,s). The actual moving radial endpoint obeys the same limits. No nonvanishing of the universal factor is inferred.

## Entire logarithmic-cover coefficients

The entire center determinants A and B have fixed Cauchy arrays at the origin in the logarithmic coordinate zeta. The infinite sums converge at every zeta. The enclosing circles can grow with the point: radius 2(norm zeta+1), envelope M >= 1 given by the supremum of the circle norm. The truncation error is at most 2 M 2^(-N), so the envelope-normalized error is uniform on the entire cover without restricting winding indices. Every translated Taylor coefficient is the Cauchy coefficient of the actual translated determinant, and is the limit of the normalized derivative of a finite global polynomial. The extraction error at every coefficient index is bounded by 2 M(deck j 0) 2^(-N). Thus no independent choice of a coefficient on a shifted sheet is necessary.

## Resummed ratios and operator norm

The shared error E bounds the difference between each determinant and its finite sum a,b. Put d=min(1,norm a,norm b), M'=1+norm a+norm b. If d>0, E<=d/2, and 2E(d+M')<=epsilon d^2, both exact and approximate denominators are protected and both reciprocal quotients are within epsilon. On every regular point some finite order satisfies the certificate. The actual cross, even and odd core operators are analytic on the energy ball of radius R; their fixed Banach-valued Cauchy arrays at radius R/2 have geometric errors on the subdisk norm e<=R/4. A joint pair and core certificate, using only the analytic envelopes (not the exact core value at the evaluation point), gives finite sums for both scalar ratios and the actual bounded-core projective resolvent. Its absolute accuracy epsilon holds for every integer deck transform where W is nonzero. The two truncation indices can depend on the point and tolerance; there is no claim of a common finite unweighted truncation order across unbounded windings.

## Remaining semantic boundary

Complete inverse-log and iterated-log coefficient arrays within each nonprincipal radial sector, together with their absolute all-order remainder and complete threshold matching at the connector, are not established here. The coefficient limits are fixed-sheet statements, not jointly uniform fixed-order threshold asymptotics over all integer windings.

The convergent global Taylor expansion in the logarithmic spectral coordinate is not the full mixed threshold transseries in radial, inverse-log and iterated-log scales. Its unweighted absolute tolerance is adaptive (point- and tolerance-dependent truncation); the uniform fixed-order error for the entire determinants is envelope-weighted. The true poles are excluded from ratio/operator error bounds. The operator is the actual bounded-core weighted-space resolvent in its certified energy domain, not an unweighted L2 continuation on all energies. No numerical evaluation of the analytic envelopes or full mixed threshold matching is claimed.

All five semantic rows remain partial. In particular the exact convergent entire-cover resummation does not itself prove that the global mixed threshold expansion has a fully separated absolute coefficient array in every inverse and iterated logarithmic scale.

## Local replay

- 89 named theorems in 11 new proof modules.
- 557 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
