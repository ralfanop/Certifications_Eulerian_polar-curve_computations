# M15 v639 — global logarithmic transfer and sheet-uniformity boundaries

Lean / Mathlib v4.19.0. Successor to v607H, semantically pinned to the 639-page manuscript M15_639_Riemann_Fricke.zip. Historical v607I prefix preserves the chronological proof family. The five pinned statements retain the same source lines, numbers, pages and SHA-256 hashes. The manuscript is not edited or uploaded.

## Verified scope

Concrete forward free-frame estimate, linear parity growth at moving proper distance, exact moving denominator lower bounds and stable global scalar / weighted operator transfer on any prescribed finite sheet set. For the actual principal-ray inverse and iterated logarithmic endpoint approximants, automatic eventual nonvanishing of both transferred denominators and a mixed remainder bound after exact parity transfer at all independent truncation orders. All-order Mobius expansion in a logarithmic momentum correction with explicit geometric remainder.

Writing d=D(x), r=1/d, the normalized forward free frame is uniformly bounded as d grows, since the concrete potential has integrable (1+t)^(-4) bound. The parity functions at d therefore satisfy |E|, |O| <= C*d uniformly in the sheet index (energy is deck invariant). On every prescribed finite sheet set the actual normalized transfer denominators have |A|,|B| >= delta/d, with d-dependent endpoint state but fixed positive delta. Thus if the error in endpoint logarithmic momentum is <= delta/(2*C*d^2), both approximate denominators have norm >= delta/(2*d), and scalar errors are at most (2*d^2/delta^2) times the momentum error. The same estimate in weighted operator norm is multiplied by a common bound for the two entire parity core operators.

On the principal ray the single fixed analytic source germ of v607H produces nonlinear endpoint polynomial approximants with radial cutoff N and independent logarithmic cutoff L. Define J=E_N*(1/d^2)^(N+1)+sum_(j=0)^N H_j*(log(log d)/log d)^L*(1/d^2)^j. The actual exact momentum error is at most J/d^3. For each fixed N,L the preceding stability condition holds eventually, with no extra nonvanishing assumption on the approximate denominators. Both actual scalar-ratio errors and the weighted operator error are at most K*J/d, where K is independent of N,L. This includes the exceptional coupling c=1/2, n>1. The exact parity basis values in the approximants still depend on the frequency and moving endpoint.

For a base momentum b and correction h, put z_I=h*O/A(b), z_D=-h*E/B(b). The two transferred scalar differences are exactly h/A(b)^2/(1-z_I) and -h/B(b)^2/(1-z_D). For |z|<=1/2 the finite geometric polynomial with N terms has remainder norm <=2*|w|*|z|^N, where w is the corresponding numerator; combining the two scalar remainders gives the weighted operator remainder. This analytic composition is at fixed parity data, not yet a fully frequency-independent radial coefficient expansion.

## Uniformity and obstructions

Weighted operator-norm transfer on an arbitrary finite sheet set, with explicit error amplification and all-order Mobius remainder. Exact normalized sheet jumps are proved to admit no sheet-independent bound on the entire integer family at the natural cubic (or inverse-logarithmic cubic) scale, in either regular scalar channel and in operator norm in all regular/resonant cases.

For each fixed sheet j, the leading jump coefficient is j times the nonzero unit jump. If all normalized jumps were bounded by C on a common punctured neighborhood and on all integral sheets, their individual norm limits would give |j|*|unit jump| <= C for every j, a contradiction. The proof covers both scalar quotients when their zero-frequency denominators are nonzero and, using core-operator independence, all three operator cases (regular, even-resonant, odd-resonant). The exceptional c=1/2, n>1 requires the inverse-log-square scale. Uniform leading coefficient convergence on arbitrary finite sheet sets follows by finite intersection. The identically zero potential Ellis case has the previously certified all-sheet Laurent series in v590Q.

## Semantic boundary

Global scalar approximants still contain frequency-dependent parity values at the moving endpoint. The full extraction of frequency-independent global scalar coefficients, and the full nonlinear coefficient extraction on nonprincipal sheets, remain open. No unbounded-sheet uniform denominator neighborhood is asserted.

The obstruction concerns the normalized jump relative to sheet zero, not a general impossibility of sheet-dependent uniform expansions or a proof about all-sheet denominator zeros. Full frequency-independent weighted-operator coefficients with uniform joint-limit remainders are still open.

Semantic rows marked partial. No ordinary unweighted L2 limiting resolvent is asserted.

## Local replay

- 46 named theorems in 7 new proof modules.
- 486 repository source modules in the audit dependency closure.
- Exact source hashes checked; all named kernel dependencies traversed, only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
