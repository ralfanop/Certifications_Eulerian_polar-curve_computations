# M15 (522 pages), Proposition 21.5 — actual weighted outgoing integral operator

Edition: `M15_522_Prosa(1).zip`, 15.tex SHA-256
`66ed70a00bb3a46323a885788d55ac72aa6fe41b868525cf3e04cfb118ed35bd`.
The precise source block of Proposition 21.5 is byte-identical to the earlier
522-page edition. The 1,665 labelled display environments matched by the
comparison (equation/align/gather/multline) are unchanged after removing
whitespace. This is not a claim about every inline formula or included figure.

## New verified implications

* `L2Kernel` constructs actual bounded integral maps on complex L²;
  the almost-everywhere kernel formulas and Hilbert–Schmidt sums are proved.
* `ConcreteGreen.outgoingGreen` is one rank-one map plus two actual
  Hilbert–Schmidt products. Pointwise kernel equals i exp(i|x−y|)/2.
  The operator is nuclear for any finite positive measure with finite
  first moment, without assuming its nuclearity. The Hilbert basis may
  have arbitrary index type.
* `Sandwich.actual_outgoing_inverse` proves a two-sided inverse of
  I+G₀ M_m when 0 ≤ m ≤ 1 and the integral of m against ν is less than 2.
  The symmetrised kernel sqrt(m(x)) G₀(x,y) sqrt(m(y)) has operator norm
  at most half this integral; Jacobson's lemma transfers the inverse
  to the original, unsymmetrised operator.
* `PotentialData` uses the actual measure dν=(v+W)dx and multipliers
  v/(v+W), W/(v+W). It constructs B, proves uniqueness of
  (I+G₀M_v)B=G₀M_W, proves nuclearity of B and the operator pencil factorisation,
  and recovers the three apex coefficients. Finite weighted first moment,
  positivity and the strict mass condition are explicit hypotheses.
* `RadiusGeometry.potential` removes the independent potential hypotheses:
  v=q/r, κ=(1−p²)/r², W=4v−2κ, with p and q the first two derivatives
  of radius r. A strict bound is proved by FTC on (0,∞):
  ((p−1)/r)' = v+p(1−p)/r². Under the displayed geometric conditions
  the correction has positive integral, hence ∫₀∞v<1 and ∫ℝv<2.
  Integrability of the density and its first moment follow from
  the corresponding integrability of v and 2v≤W≤4v.
* `AstraBridge` connects the two independently developed nuclear
  definitions: the Riesz representative of each bounded functional is
  rescaled together with its partner to balanced square-summable vectors.
  The actual B equals Astra's radial inverse formula; its Plemelj
  determinant germ satisfies the full complex-analytic Statement of
  Proposition 21.5, including convergence and all three identities in (2161).
  `absolute_pencil_apex` transfers the Statement to an absolute determinant
  satisfying the stated Jacobi laws. Those laws are hypotheses, not conclusions.

The recovered Astra modules in ConcreteAstra21Sources.json are from
SUPPLEMENTARY/JostPais/Lean_21_5 in the newer user-supplied ZIP. Their only
transformation is collision-free import/module renaming; reversing it
reproduces each original SHA-256. Their existing proofs are reused, not
counted as new. The previous PR's modules are hash-pinned.

## Remaining exact semantic obligations

1. Construct the normalized order-two profile and its proper-distance
   inverse in Lean; discharge all the `RadiusGeometry` fields from
   the explicit hyperbolic profile (Lem. 21.1, including positivity,
   smoothness at the throat and first-moment decay). Do not claim this
   instantiation has already been verified.
2. Prove the standard trace-class Fredholm determinant/Jost–Pais identity
   for the actual pencil, or prove its Jacobi laws independently and
   identify it with the scattering Jost amplitude. The previously checked
   ordered minors and iterated integrands are not by themselves a proof
   of the infinite determinant identity. Rakityansky (2022), §6.7 and
   Appendix F.3.2, give background on the derivative/resolvent approach.
   The full-line normalization in the manuscript must be preserved.

This block proves the operator construction and complex germ under stated
geometric conditions; it does not mark the entire proposition as fully
semantically certified for the explicit Eulerian profile.
