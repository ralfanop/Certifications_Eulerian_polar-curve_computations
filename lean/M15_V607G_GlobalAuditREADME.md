# M15 v633 — frequency-independent coefficients and global Jost transfer

Lean / Mathlib v4.19.0. This new proof block follows v607F, rebased semantically to the supplied 633-page manuscript M15_633_Riemann_Stereographic(1).zip. The v607G module prefix is retained to preserve the chronological module family. The five previously pinned equation labels retain exactly the same numbers, pages, source lines, and SHA-256 hashes in the new edition. The manuscript itself is neither edited nor uploaded.

## Verified scope

Exact real-ray dilation, frequency-independent Volterra kernel and weight, exact coefficient transport, explicit rational-germ coefficients to all orders; leading and first inverse-log coefficients on every radial layer, mixed endpoint error, the leading exceptional rational-germ coefficient, exact global Jost parity transfer, and convergent radial series for both scalar ratios at sufficiently small fixed positive imaginary frequency.

Set r=1/D(x), q=ir, s=D(t)/D(x)>0, v=D(u)/D(x)>0. An exact real change of variables gives K(s,v)=1_(s<v) exp(-2(v-s))(s/v)^3 and w(v)=-v^(-3) for s,v>=1. The weight has mass 1/2. The fixed source is b[p](s)=s^3 integral_(s,infinity) exp(-2(v-s)) p(v)/v^4 dv. For measurable p of at most linear growth |p(v)|<=Cv, |b[p](s)|<=C/2 uniformly. The genuine normalized nonlinear coefficients agree identically with the fixed recursion applied to p_x(v)=D(U(D(x)v))^4 P(U(D(x)v)).

All rational potential-germ coefficients are explicit. Write a=nk, b=(n-1)/a, A=(1-2c)/(4a^2), B=(1-4c)(n-1)/(8a^4). The germ coefficient at j is A(j+1)b^j + 1_(j>=2) B binomial(j+1,3)b^(j-2). Its convergent power series and uniqueness are both certified. The coefficients at c=1/2 start with 0,0,halfBeta, with halfBeta nonzero if n>1.

The universal radial coefficients U_j(s) are obtained using the fixed kernel/weight with source b[1], independent of geometry and frequency. If a_j denotes the actual rational-germ coefficient and ell=log D(x), the fixed-radial-layer approximation is (a_0+a_1/x)^(j+1) U_j(s) with uniform error H_j/x^2 for all s>=1. At the matching point the coefficient of 1/ell is (2nk)(j+1)a_0^j a_1 U_j(1); the constant term is a_0^(j+1) U_j(1). For the exceptional case the first two extracted terms vanish and the next rational-germ coefficient is explicitly nonzero; the separate higher rescaled-source extraction remains open. The mixed truncated Riccati remainder at the endpoint is E_N r^(2N+2)+sum_(j=0)^N H_j r^(2j)/x^2.

## Global transfer

Exact global projective transfer and explicit denominator-dependent mixed error in weighted operator norm. For sufficiently small fixed positive imaginary frequency the actual radial truncations converge to the global projective operator in norm. In the nonresonant case the zero, linear, and quadratic operator coefficients are certified.

The parity Wronskian E O' - E' O is identically one. At physical distance D(x) the global outgoing state equals the genuine moving-ray Jost state. If its first component is nonzero, lambda=f'/f=iq-riccati, and A=f(O'-lambda O), B=f(lambda E-E'). Thus the scalar ratios are exact Möbius ratios of the moving logarithmic momentum. Their difference formulas have numerator lambda-mu (or its negative) and the product of the corresponding two scalar denominators. This yields quantitative operator-norm error with the same explicit denominator products; the error in logarithmic momentum equals D(x)^(-3) times the scaled Riccati error. Both exact radial-series ratios and their projective resolvent converge in norm for each sufficiently small fixed q=ir. Regular threshold quadratic operator coefficient: -C'(0) plus the scalar quadratic coefficients times the even/odd zero-energy operators, minus the scalar zero-order ratios times the corresponding energy derivatives.

## Semantic boundary

Higher inverse-logarithmic and iterated-logarithmic coefficients of the moving source are not yet extracted to arbitrary order. No all-sheet uniformity is asserted; the rescaling and quantitative frequency-independent mixed bounds are on the real generator ray.

Uniform control of the approximate parity denominators in the joint low-frequency limit, complete generalized logarithmic series of the two scalar ratios, and full operator-norm asymptotic series in all resonant and non-real-sheet regimes remain open. No ordinary unweighted L2 limiting resolvent at zero is asserted.

The proof does not claim convergence of the full asymptotic expansion in a joint frequency/sheet limit, and approximate-ratio denominator assumptions remain explicit. The 633-page manuscript is unchanged. Semantic delta rows are marked partial.

## Local replay

- 97 named theorems in 12 new proof modules.
- 447 repository source modules in the audit dependency closure.
- Exact source hashes checked; all named kernel dependencies traversed, with only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in the new modules.
