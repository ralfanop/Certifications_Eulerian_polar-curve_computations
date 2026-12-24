# M15 order-two Eulerian profile: concrete outgoing operator

Canonical edition: M15_522_Prosa(1).zip, 15.tex SHA-256
66ed70a00bb3a46323a885788d55ac72aa6fe41b868525cf3e04cfb118ed35bd.
The Proposition 21.5 TeX block is identical to the preceding edition.
This is an incremental extension of PR #1323, not a change to the manuscript.

For s = sqrt(2), define f(u) = 2 integral_0^1 sinh(ut/s) dt.
This is an everywhere-defined smooth profile with
h = 1 + f^2; for u != 0, h equals the exact formula in (2121).
The derivatives f' and f'' are obtained by dominated differentiation of a
compact interval, with a constructed uniform bound. In particular
f' >= 1/s and f f'' >= 0, so 2 h h'' - (1+(h')^2) >= 1.

The proper distance x(u)=integral_0^u sqrt(1+(h')^2) dt is a strictly
increasing bijection of the real line. Lean constructs its continuous inverse
and differentiates it, proving the first and second derivatives of r=h∘u.
r'' is positive and integrable by FTC and |r'|<1. A linear lower bound for
r at infinity gives a uniform bound on |x|/r, hence integrability of v=r''/r
and of |x|v. The strict bound integral v < 2 follows from the radial flux
identity and the strictly positive correction on the open half-line.
The curvature inequality above gives W>0; kappa>0 gives W<=4v.
No hypotheses of regularity, finite weighted first moment, or small mass
remain in the concrete potential construction used here.

The Hilbert space L²((v+W)dx) is nontrivial. The prior proofs of the outgoing
Green integral operator and the two-sided inverse therefore apply to this
specific measure and these exact multipliers. The relative operator B is
unique and nuclear, and the concrete affine pencil factorises.
All three apex coefficient identities are proved for the complex
trace-exponential determinant germs of B.

## Remaining scope

The sharper N>=u^4/192 inequality, X monotonicity, O(x^-4) decay, and
kappa<=v from Lemma 21.1 are not claimed. The weaker curvature inequality
is sufficient for the positivity and integrability required here.
The standard Fredholm determinant/Jost Wronskian identification remains
unproved. The absolute-pencil conclusion still takes Jacobi variations
as explicit hypotheses; the relative trace-exponential germ is not
asserted to be the Jost Wronskian. The semantic CSV records these limits.

Lean 4.19.0 / Mathlib 4.19.0. Three focused CI groups replay exact sources
and audit named results; no numerical sampling is substituted for proof.
