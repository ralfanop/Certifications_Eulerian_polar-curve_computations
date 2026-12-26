# M15 v607 — mixed Volterra remainder certificates

This independent Lean 4.19.0 / Mathlib 4.19.0 block follows the pinned v607 manuscript and the preceding inverse-log certificates. It does not edit the manuscript.

## Verified scope

Exact Jost tail and momentum on each fixed complex ray; all-order mixed-scale remainder bounds at the moving cutoff; exact improper nonlinear Riccati equation and abstract quadratic Picard and weighted defect estimates. Absolute convergence and quadratic Picard bounds for the scaled actual Riccati equation under explicit weighted mass and boundedness hypotheses. Concrete weighted Riccati mass and all-order mixed nonlinear error certified for the moving cutoff on each fixed ray.

The general nonlinear equation is `f=b+T(f²)` with a bounded measurable causal kernel and integrable weight of mass at most A. On a ball of radius R, assuming AR ≤ 1/2 and the forcing is bounded by R/2, the Nth quadratic iterate started at b satisfies the error estimate A R² (2RA)^N. A weighted defect estimate controls both the residual of the approximation and the kernel/weight approximation. The mixed-scale lemmas show that a strictly positive exponential radial gap dominates any finite family of real powers of logarithms and iterated logarithms (with eventual agreement of the clamped and raw logarithms for natural powers).

For the concrete Jost tail, at q=i/D(x), D(x) the positive proper distance, the potential mass is at most C/D(x)^3. Thus the linear Jost Picard approximant at order N has error at most 2(C/D(x)^2)^(N+1), and the normalized momentum error at most 2(C/D(x)^2)^(N+2). The actual logarithmic derivative modTail/F satisfies the exact improper nonlinear Riccati-Volterra equation wherever the Jost solution has no zeros along the ray.

The positive increasing normalization rho gives the scaled unknown rho³ modTail/F, with causal kernel bounded by one and nonlinear weight -J/rho³. The scaled integral is absolutely convergent under its stated weighted assumptions and the general quadratic estimate applies.

With rho(t)=D(max(x,t)), the concrete nonlinear mass is at most D(x)^(-2). For sufficiently large x (depending on the fixed ray) there is a constant M independent of N and t≥x such that the error is at most M² r² (2M r²)^N, r=1/D(x). The mixed limit is zero after multiplication by r^(-m) times arbitrary finite natural powers of logarithms and iterated logarithms whenever m<2(N+1).

## Semantic boundary

The Picard approximants retain their full frequency-dependent integrals. Extracting explicit mixed-power coefficients at all radial orders and propagating them into global Jost ratios and the operator resolvent remains open. Constants may depend on the fixed ray; no uniformity over unbounded sheet index is asserted.

## Replay

- 84 named theorems in 14 new proof modules.
- 204 repository source modules in the root dependency closure, including the audit root.
- Source SHA-256 checks and exact theorem ledger; union of transitive kernel axioms restricted to propext, Classical.choice and Quot.sound.
- No sorry or admitted proof in the new modules.

The semantic delta marks the outgoing-equation correspondences partial, not complete. The independent CI workflow recompiles the source closure against the pinned toolchain.
