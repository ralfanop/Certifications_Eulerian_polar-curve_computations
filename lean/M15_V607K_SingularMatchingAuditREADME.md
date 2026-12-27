# M15 v639 — singular matching with a fixed asymptotic parity basis

Lean / Mathlib v4.19.0. Successor to v607J, pinned to the unchanged 639-page manuscript M15_639_Riemann_Fricke.zip. Five semantic anchors retain their original exact source hashes, labels and page numbers. No manuscript upload or modification.

## Exact construction

For w complex and t real, use C_w(t)=cosh(w*t), S_w(t)=sinh(w*t)/w with S_0(t)=t. The free inverse frame acting on physical Cauchy data (f,p) is
Z_w(t)=(C_w*f-S_w*p, -w^2*S_w*f+C_w*p).
Its determinant is one and its spatial derivative is (-S_w*V*f,C_w*V*f).
For the actual Eulerian potential bounded by M/(1+t)^4, compactify the half-line by s=1-1/(1+t). Gronwall gives a bound independent of the moving endpoint when |w|d<=1, and the increment is bounded by K*exp(K)*||v||*(1/(1+a)-1/(1+b)).

At zero frequency this constructs the actual limit P(v) of Z_0(t) as t tends to infinity, with an O(1/t) error. In particular E=P(1,0) and O=P(0,1) satisfy det(E,O)=1. The exact inverse fixed coordinates of z are (det(z,O),det(E,z)), with a bounded linear change of coordinates. At d=1/r the actual inner frames converge to P(v), and their fixed coordinates converge to the corresponding fixed coordinates of P(v), with an explicit bound C*||v||/d for d>=4. The proof compares at t=d/4, using even analyticity and the compactified increments. The matching estimate is not a hypothesis.

## All-order inner coefficient estimates

For every fixed t, the actual frame, its velocity, and its fixed-basis coordinates are entire and even in w. The Cauchy coefficients are fixed on one contour and proved independent of its radius. All odd coefficients vanish for the frame and fixed coordinates. With a constant A independent of t and w, the coefficients have bounds A*||v||*(1+t)^m; the geometric Taylor remainder after N terms is bounded by 2*A*||v||*(|w|*(1+t))^N on |w|*(1+t)<=1/2. The velocity estimate contains an additional factor (1+t)^(-2), and the increment coefficient estimate an additional factor 1/(1+a)-1/(1+b). These are estimates for the actual Eulerian ODE, not arbitrary formal coefficient arrays.

## Global Jost identity

On each fixed logarithmic sheet j the actual outgoing regular-frame vector at d=1/r equals (S-exp(-1)*sinh(1)*U, r*(exp(-1)*cosh(1)*U-S)), and tends to (1,0). The exact determinant identities with the two actual parity frames therefore identify O.2=A0 and E.2=-B0, with E.1*A0+O.1*B0=1. The fixed coordinates of the outgoing limiting vector are precisely (A0,B0). No exception in c or n beyond the underlying Eulerian geometry hypotheses is used for these estimates.

## Semantic boundary

The full nonlinear absolute radial/logarithmic expansions of the moving-endpoint connection coefficients and hence of the interacting Jost ratios are not constructed at all orders. The Cauchy coefficients still depend on the spatial position; their finite parts and the outer contributions must be extracted jointly. The all-order inner remainder requires |w|(1+t)<=1/2; it cannot be asserted small at d=1/r.

Full all-order absolute weighted operator expansion remains open for the interacting potential, pending the spatial finite-part extraction and outer matching at every order. No new all-integer uniform remainder is asserted.

Previous sheet-jump and denominator results remain as in v607J. The inner coefficients are independent of the frequency, not of t. Evaluating the inner Taylor remainder directly at d=1/r does not furnish an absolute expansion. The next analytic step is subtraction of the spatially divergent parts and construction of their finite parts with the outer Volterra coefficients, including inverse and iterated logarithms in the exceptional case. Five semantic rows remain partial.

## Local replay

- 88 named theorems in 9 new proof modules.
- 504 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
