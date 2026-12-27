# M15 v639 — spatial integral finite parts and Volterra matching

Lean / Mathlib v4.19.0. Successor to v607K, pinned to the unchanged 639-page manuscript M15_639_Riemann_Fricke.zip. Five semantic anchors retain their original exact source hashes, labels and page numbers. No manuscript upload or modification.

## Actual spatial coefficient equations

The Cauchy integral can be differentiated in the spatial variable under a dominated derivative bound. Let Y_w be the physical second-order system, and let E_0,O_0 be the exact zero-energy parity columns, with determinant one. Write Y_w=Psi_0 U_w, where Psi_0 has columns E_0,O_0. In this fixed-frequency-independent basis U'_w=w^2 L(t) U_w, where L(t) z=(-b(t),a(t))*(a(t) z_1+b(t) z_2), and a,b are the position components of E_0,O_0. Thus the actual even Cauchy coefficients obey u_0=v and u'_(m+1)=L u_m. The growth bound is C_m t^(3m) for t>=1.

## Integral finite-part scheme

The zero-energy regular-frame tail has an exact backward Volterra equation based on its true asymptotic limit. N backward iterates approximate it with error at most 2 exp(K)||v|| K^N/t^N for t>=1. The resulting zero-energy kernel approximants L_p have pointwise operator error C_p/t^p. This is proved for the concrete Eulerian potential, not posited as an asymptotic expansion.

For a prescribed p>0 and coefficient order m, define integral models recursively from the constant model u_0=v. Given an approximation F of the previous coefficient, pick a sufficiently deep L_N. The finite part at the next order is

    l = u_(m+1)(1) + integral_[1,infinity) (L(t)u_m(t)-L_N(t)F(t)) dt.

The integrand is absolutely integrable: its norm is bounded by C/t^(p+1), using a more accurate previous model and the polynomial growth bound. The corresponding model for u_(m+1) is l + integral_[1,t] L_N(s)F(s) ds. The renormalized coefficient tends to l with norm error <= C/(p*t^p). For every m,p, there is such a finite recursive model. The subtraction is anchored at t=1 and uses exact frequency-independent integral counterterms. It is not asserted to be the canonical monomial/log coefficient array.

## Actual moving-endpoint matching

At d=1/r choose a=sqrt(d). The finite-part Cauchy coefficient sum at a has a Taylor remainder bounded by 2 C||v||(1+a)^2 (|r|(1+a))^(2N) plus a radial model error H_N/a^p. Reconstruction of the physical/free frame multiplies this by at most G(1+a)^2. A finite forward Volterra sequence from a to d controls the terminal error by twice the seed error plus 2 exp(K)||v|| (K/a)^J. Selecting independent depths p=2s+2, N=s+2 and J=2s proves for every s the concrete moving-endpoint error <= D_s/d^s. Neither Taylor extrapolation to |r|d=1 nor a formal divergent series is used.

For any sheet, the normalized outgoing frame based on logarithmic momentum b and the approximated parity endpoints give the Jost determinants. Errors are bounded by the outer momentum error times the actual parity position norm, plus 2 times the normalized outgoing frame norm times the inner endpoint error. On the principal sheet the previously proved log polynomial momentum is substituted; the combined determinant error is bounded by C*logEndpointError/d^2+2||Z_out(b)|| K/d^s. The two-denominator stability theorem controls scalar ratios and the weighted/core resolvent in operator norm, uniformly on a prescribed finite family of sheets whenever the respective determinant errors are <= delta/(2d).

## Exceptional coupling

For c=1/2, the actual proper-distance potential satisfies (log t)^2 t^4 V(t) -> -2(n-1)/(2 n k)^2, nonzero for n>1 and k>0. This uses the actual generator-distance comparison and the exact exceptional tail theorem. Consequently t^3 V(t) is absolutely integrable at infinity and the norm of its tail integral is <= C/log a for all sufficiently large a. The general integral finite-part and endpoint results also apply at this coupling without dividing by the generic leading tail coefficient.

## Semantic boundary

The integral counterterms are chosen at each prescribed accuracy; they do not extract a coherent canonical array in absolute powers of r, inverse logarithms and iterated logarithms. Those monomial coefficients, especially on nonprincipal sheets, and genuinely joint all-integer uniformity are not yet identified. The explicit outer logarithmic matching here is principal-sheet; determinant perturbation holds for each sheet and stability on finite families.

A canonical full absolute multi-scale operator expansion, including the nonprincipal-sheet outer coefficients and uniform bounds over all integer sheets, remains open. This block establishes integral models and quantitative transfer, not that absolute coefficient identification.

Five semantic rows remain partial; no claim of a complete canonical all-order absolute expansion or all-sheet uniformity is made.

## Local replay

- 74 named theorems in 15 new proof modules.
- 520 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
