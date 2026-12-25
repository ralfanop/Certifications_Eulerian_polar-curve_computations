# M15 v574: normalized static Fredholm–Volterra closure

Canonical source: 574-page M15_540_Rimandi-2.zip, exact line and edition
hashes in the semantic delta. Lean and Mathlib v4.19.0. **221 new named
theorems** in 17 new proof modules.

The static mass is proved finite for all strictly positive normalized
integer Eulerian orders, directly from the hyperbolic-sine moment profile.
The actual weighted integral operator from the previous block is used
throughout. The entire Fredholm integral minor series is proved to match
the trace-log germ of that operator on a neighborhood of zero, uniquely
extend it to the complex plane, and equal the full Volterra limit.
Global invertibility is equivalent to its nonvanishing. Ordered minors,
factorial convergence, the causal operator's vanishing power traces,
global resolvent, actual radial ODE, normalized even bounded resonance,
and the positive first eigenfunction are all proved.

The exact threshold extends to compact tests, the closed quadratic
form, and the actual complex self-adjoint H² Hamiltonian from the
previous normalized-family construction. The final theorems quantify
over every positive natural order. There is no sampling or finite
cutoff as a substitute for general proof.

Scope: the core mathematical assertions of Proposition 11.12 and
equations 1353–1357. The manuscript's specific numerical trace majorant
and alternate argument for nodes are not claimed for every generator.
The global determinant here is the unique entire extension of the
trace-log germ; no independent spectral product is used. This is
a statement about the static radial Hamiltonian, not a certificate
of dynamical spacetime stability or material traversability.

The verifier replays the exact source closure and audits the union
of kernel dependencies of each named theorem (standard Lean axioms
only). Unused-section-variable lint is disabled in a few generalized
modules only; warnings-as-errors and kernel checks remain enabled.
