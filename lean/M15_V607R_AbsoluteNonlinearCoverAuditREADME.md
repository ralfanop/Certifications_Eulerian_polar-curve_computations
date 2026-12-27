# M15 v641 — absolute nonlinear log coefficients and normalized complete-cover resolvent

Lean / Mathlib v4.19.0. Successor to v607Q, unchanged 641-page manuscript M15_641_Editorial_Revision_8(2).zip. Four semantic rows and all five edition anchors retain source hashes, labels and pages. No manuscript upload or modification. Scope restricted to the spectral/Jost block; other chapters are not edited.

## Mathematical result

Absolute log-polynomial layers of the translated concrete distance, Jacobian and source are constructed with frequency-independent coefficients and spatial polynomial envelopes. The all-order coefficient calculus is closed under product, sums, pullback and absolutely convergent causal integration on an infinite ray, with remainder bounds. The quadratic causal radial recursion preserves admissible jets at every radial order, recursively by convolution and coefficient integration, with uniqueness at each spatial point. The actual outgoing exponential phase admits the same absolute jets with fixed causal damping. For every deck index and every radial sector, the actual scaled nonlinear Volterra coefficient has a unique absolute log-polynomial expansion; the construction admits arbitrary complex coupling, including c=1/2. At the actual moving endpoint the absolute arrays have independent radial and logarithmic error bounds, with the leading exceptional layer at index 2(i+1) and every earlier layer zero. The separated arrays are propagated through the exact moving arc and momentum, with the previous independent mixed-error rate recovered by increasing the logarithmic truncation order.

For every integer deck index, with a single pair of truncation orders N,L on a common energy disk, homogeneous Jost products D=AB, E=A^2, O=B^2 and the homogeneous Green operator admit simultaneous Taylor approximations. The homogeneous Green error is bounded by 24 M H (2^{-N}+2^{-L}), with M a certified positive sheet-dependent analytic envelope and H the common energy envelope. The normalized projective residuals for both exact scalar ratios and the actual weighted Green operator have uniform fixed-order bounds 2*2^{-N} and 24*(2^{-N}+2^{-L}), respectively, at regular points. The new separated endpoint approximants are moreover transferred to both actual ratios and the weighted-core operator on arbitrary prescribed finite sheet families with protected center denominators. Their actual radial Green integral operator approximation and its action on every weighted input satisfy the same C*r*(r^(2*(N+1))+log(1/r)^(-L-1)) error.

Here the actual operator is a continuous linear map from the exponentially weighted L2 space with weight s to the weighted L2 space with weight -s, where s is the previously certified coreWeight(c,R). This is not an unweighted L2 norm statement. The complex coupling c is unrestricted, including c=1/2, and the generator satisfies the prior concrete geometry hypotheses. The new homogeneous normalized estimates use the entire infinite deck family at a fixed order. The absolute log-polynomial outer coefficient estimates have sheet-dependent constants (or common constants on finite families by finite maxima).

## Remaining semantic boundary

The actual global parity-center coefficient array, simultaneous unweighted logarithmic remainders on unbounded windings, and absolute unweighted uniformity at resonant poles are not inferred.

This is a homogeneous, weighted error and a normalized cross-multiplied residual, not a uniform absolute error of meromorphic ratios or resolvent across all windings. Division by the approximate denominator is not asserted uniformly across unbounded windings. Absolute errors in the weighted-core operator norm on finite sheet families remain applicable. Exact global center coefficients are not separated by the homogeneous cover Taylor expansion.

## Local replay

- 128 named theorems in 16 new proof modules.
- 594 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
