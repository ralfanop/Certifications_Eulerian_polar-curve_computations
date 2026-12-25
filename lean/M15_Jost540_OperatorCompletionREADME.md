# M15 — closed form, real L² realization and exact operator threshold

Edition: M15_540_Rimandi(1).zip, 540 pages, 15.tex SHA-256
feb1208ae71d5fbcdf8dcbc42a7139c831fbf6d44f6c10b2cbf20c0f4716eba3. Lean 4.19.0 / Mathlib v4.19.0.

9 new modules and 136 named theorems, on top of #1333.
The batch proves global bounds on the concrete normalized n=2 potentials,
constructs multipliers on real L², and proves closability and dense
domain of the derivative on compact C¹ tests. The graph closure is
complete and its first projection injective by the distributional
fundamental lemma. Shifted form norms are quantitatively equivalent.

Using the true Hilbert graph and the Lax–Milgram theorem, it constructs
a bounded symmetric injective shifted resolvent with dense range. Its
shifted inverse is a partially defined LinearPMap, proved self-adjoint
and closed. No abstract spectral assumptions are imposed on the
Eulerian realization. The domain has a graph-closed first derivative
and a weak second derivative; the action is exactly -ddf+(v-cW)f.
The equation holds on compact C² functions and in the weak formulation
on the whole operator domain. The operator domain is common to all
real couplings. The closed form and operator are nonnegative iff the
coupling is at or below the first static Fredholm threshold; above it a
negative operator expectation is proved by density in the form norm.

Scope: this is the real L² realization. The maximal weak H¹ graph
identification and the complex H² realization remain open in the
formalization. Eq. (1258) is therefore marked partial, not fully
certified. We prove the mathematical statements, not physical
realizability or macroscopic safety.

All listed declarations are compiled with warnings as errors. The audit
permits only propext, Classical.choice and Quot.sound. Six semantic
registrations are pinned to manuscript labels, source lines and hashes.
