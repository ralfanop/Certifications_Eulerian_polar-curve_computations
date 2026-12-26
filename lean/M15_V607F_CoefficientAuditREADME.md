# M15 v607 — mixed Volterra coefficient certificates

This independent Lean 4.19.0 / Mathlib 4.19.0 block follows the exact pinned 607-page manuscript and the preceding Volterra remainder audit. The manuscript is not edited.

## Verified scope

Stabilized radial coefficient convolution, exact coefficientwise integral, Catalan majorants and Lipschitz source stability; actual outgoing scaled Riccati on a fixed complex ray with a convergent frozen-profile series and independent radial mixed-log error; actual real-ray source polynomial from one analytic Eulerian potential germ, with all independent inverse-generator truncation orders, uniform coefficientwise error, inverse-log and iterated-log envelope and joint finite mixed-profile remainder.

For the general integral equation f=b+z T(f²), the stabilized coefficient recursion is a_0=b, a_(j+1)=T(sum_(p+q=j) a_p a_q). All coefficient integrals are verified integrable; polynomial Picard evaluation commutes with the integral. If the weight mass is at most A and the source is bounded by B, the coefficient majorant is Cat_j A^j B^(j+1) and the source Lipschitz bound is (j+1) Cat_j A^j B^j times the sup norm error. The frozen-profile series is absolutely convergent if 4AB|z|<1 and agrees with the actual Picard limit when the latter exists.

For the concrete outgoing Riccati equation, at q=i/D(x), r=1/D(x), the positive proper-distance normalization is rho(t)=D(max(x,t)). The radial factor is z=r², and its remaining weight has integral mass at most one. The stabilized radial truncation at order N approximates the actual nonlinear solution uniformly for t≥x with error E_N r^(2N+2). The convergent series follows on each fixed ray for sufficiently large x; this is a profile expansion, because the kernel itself depends on x. The radial error remains negligible after every fixed finite iterated-log normalization and radial factor r^(-m) with m<2(N+1).

On the real ray the actual source uses the proper density D'(u)/D(u)^4. Its integral, after restriction to u>t, equals 1/(3D(t)^3); therefore the scaled source operator has norm at most 1/3. The analytic Eulerian potential germ determines one family of inverse-generator coefficients. Each truncation at order L has a uniform tail error O(x^(-L-1)), which propagates through every radial coefficient with the explicit Catalan Lipschitz bound. The resulting bivariate finite profile expansion has second-variable polynomial degree at most (j+1)L at radial layer j. For the actual solution the independent error envelope is E_N r^(2N+2)+sum_(j=0)^N H_j r^(2j)/x^(L+1), for x sufficiently large, t≥x. Each layer's error has inverse-log order L+1 because log D(x)/x tends to 2nk. For every finite list of nonnegative iterated-log exponents whose sum is at most L, the corresponding weighted coefficient error tends to zero.

## Semantic boundary

The radial-layer coefficient functions still depend on the moving rescaled kernel, the ray and the frequency (including x/u under the integral). They are not yet constant coefficients of the generalized logarithmic expansion in q. Asymptotically expanding those profiles themselves, matching across the global Jost solutions and propagating to the two scalar ratios and the operator-norm resolvent remain open. No uniformity over unbounded sheet index, nor inverse-source estimate on non-real sheets, is asserted.

## Replay

- 103 named theorems in 19 new proof modules.
- 435 repository source modules in the root dependency closure, including the audit root.
- Exact source SHA-256 ledger; union of transitive kernel axioms restricted to propext, Classical.choice and Quot.sound.
- No admitted proofs in the new modules.

The semantic delta marks the outgoing-equation correspondences partial, not complete. The independent CI workflow recompiles the exact source closure against the pinned toolchain.
