# M15: optimal absolute central-slope remainder constants through order 20

This proof concerns the normalized odd and even central slopes in Theorem 7.10 and Conjecture 7.12. It does not assert the original signed enveloping property at orders where that property fails. The accompanying Python program checks the rational comparisons; the analytic inequalities below are a mathematical proof, not a Lean kernel certificate.

## 1. Uniform analytic remainder

Write M=N+2 for odd n and M=N+3 for even n. In the notation of the manuscript the normalized slopes are respectively (N/M)^(3/2) Psi_M and (N/M)^(5/2) Psi_M, where Psi_M is the sinc-power integral divided by the Gaussian integral with exponent -Mu^2/6. Here M is even. Use the manuscript's exact Fourier identities and classical Euler sine product. Set t=u^2 and f(t)=sum_{l>=2} beta_l t^l, beta_l=zeta(2l)/(l*pi^(2l)). The coefficients are positive and beta_l<2/9^l. For 0<=u<=1 the integrand is u^2 exp(-Mu^2/6) exp(-M f(t)). Define U=sum_{l=2}^{50} beta_l+2/(8*9^50); thus f(1)<U.

Let P=30. Taylor's formula for exp(-w) on w>=0 gives absolute error <= w^P/P! after degree P-1. For each k<P retain the terms of f(t)^k of degree strictly less than P+k. All coefficients are positive; the discarded part is <= t^(P+k)(U^k minus the retained coefficient sum). For k=P the retained polynomial is zero and the same bound applies to the Taylor error. The exact normalized Gaussian moment of t^r is 6^r G(r)/M^r, G(r)=(2r+1)!/(4^r r!). Therefore the integrated error on [0,1] is <= A/M^P, where A is the sum computed in the certificate. The retained polynomial gives the coefficients c_j via the formal exponential recurrence in the manuscript.

To extend the Gaussian polynomial integral from 1 to infinity, split exp(-Mu^2/6) into two factors exp(-Mu^2/12). The Gaussian moment at half the exponent increases by 2^(r+3/2)<2^(r+2); extracting exp(-M/12) and bounding M^-j by 2048^-j gives precisely the polynomial contribution to D. The sinc integral over [1,pi] is bounded by the Gaussian tail using sin(u)/u<=exp(-u^2/6), so its normalized contribution is <3 exp(-M/12). Over [pi,infinity), the bound is pi^(3-M)/(M-3) divided by the Gaussian integral. The reciprocal Gaussian integral is <M^(3/2); for M>=2048 this gives at most 2M*3^(3-M)<exp(-M/12), since 3>exp(1) and 54M<exp(11M/12) (already implied by its quadratic Taylor term). The additive constant 5 in D therefore suffices. Consequently |Psi_M-sum_{k<P} c_k/M^k| <= A/M^P+D exp(-M/12).

For parity parameter (b,alpha)=(2,3/2) or (3,5/2), multiply by (N/M)^alpha and expand each c_k x^k (1+bx)^(-alpha-k), x=1/N. Taylor's theorem on x>=0 bounds the discarded degree-P term by |c_k binom(-alpha-k,P-k)| b^(P-k) x^P, since the magnitude of the relevant derivative decreases. Summing gives H. The exact comparisons A+H<5*10^37 and D<10 are replayed by the certificate. The resulting normalized remainder after degree 29 obeys

    |R_30(N)| <= 5*10^37/N^30 + 10 exp(-N/12), N>=2048.

## 2. Tail sign and envelope

For a_j=d_j or e_j define R_j=normalized slope minus the sum up to j-1. For j<=21, N>=2048, the absolute difference between N^j R_j and a_j is bounded above by

    sum_{k=j+1}^{29} |a_k|/2048^(k-j)
    + 5*10^37/2048^(30-j)
    + 10*170!*12^170/2048^(170-j).

The last term follows from exp(-y)<=170!/y^170. The program verifies this is strictly smaller than |a_j| in all 42 cases and that consecutive coefficients have opposite signs. Thus R_j has the sign of a_j. As R_j=a_j/N^j+R_{j+1}, its signed normalized ratio lies strictly between 0 and 1 for j<=20. Its limit is 1 by the established all-order expansions (alternatively by the explicit remainder above).

## 3. Finite domain and optimal constants

For 3<=n<=2047 (even n>=4), compute the Eulerian row with the exact integer recurrence. The normalized slope is sqrt(r*pi), r rational: r=s_n^2 N/216 or r=t_n^2 N/864. Machin's identity with alternating rational arctangent sums encloses pi. Integer square roots at scale 10^120 then enclose the slope. All 40,900 comparisons use exact rational endpoints, including comparisons between candidate maximizing values of |N^j R_j/a_j|. The finite domain deliberately overlaps the uniform analytic domain at N=2048.

For orders where all finite absolute ratios are below 1, the optimal constant is |a_j| by the asymptotic limit. Otherwise the unique finite maximizer n_* has lower endpoint strictly above 1 and above every competing upper endpoint. Since the entire analytic tail has ratio <1, the optimal constant is

    K_j = N_*^j |sqrt(r_* pi) - sum_{k<j} a_k/N_*^k|.

Odd: asymptotic for j=1,...,9; finite maximizing n_* for j=10,...,20 is 7,7,7,9,9,9,11,11,11,13,13.
Even: asymptotic for j=1,...,17; n_*=12 for j=18,19,20.
The signed envelope already fails at odd j=10 (n=5,7,9,11), and the sign itself fails at some higher orders. These absolute optimal bounds therefore replace, rather than assert, that stronger statement on the exceptional domain. Multiplying by the manuscript's normalization gives the physical slopes' bounds with no additive exponential term. Each constant is minimal on the full admissible integer domain.

## Verification scope

Run python3 m15_optimal_remainders_20.py. The code uses only Python exact integer and Fraction arithmetic, with no floating point or third-party dependencies. The CI replay checks coefficient generation, uniform-bound arithmetic and finite maximizers; the classical analytic input and the proof of the analytic inequalities are given above, not machine-formalized by this replay.
