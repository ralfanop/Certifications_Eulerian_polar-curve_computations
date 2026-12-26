# M15 v574: complete complex Fredholm determinant and invertibility criterion

This delta adds 101 named Lean theorems in 13 modules, with exact source closure and Mathlib 4.19.0. Source edition: M15_540_Rimandi-2.zip (574 pages; 15.tex SHA-256 8208e12accad89654dabff448e686966312244f1675797a990a082782406890c).
It advances equation (1347), page 288 (eq:jp-outgoing-2) from the previous partial extension to the exact operator correspondence on the stated domain.

* For Im q > 0, every power trace of the actual physical weighted integral operator equals the corresponding trace of the exponentially modulated kernel, by cyclic diagonal equality (not by assuming an unbounded similarity).
* The modulated operator and its triangular Volterra part are genuinely nuclear. The rank-one plus Hilbert–Schmidt factorization uses the finite first moment; every Volterra trace vanishes. Factorial bounds on its operator powers prove convergence of the entire causal Neumann resolvent.
* The trace-log germ of the actual physical operator equals the complete series of integrated Fredholm minors, with equality throughout the disk in which the operator norm of the scaled pencil is < 1. The unique entire continuation has value at 1 equal to the incoming Jost amplitude and to the Wronskian divided by 2 i q. The real nonzero boundary is recovered from the previously certified signed operator.
* For every complex q with Im q >= 0 and q != 0, every real sigma and arbitrary complex z, the physical pencil I+K is invertible iff the actual determinant is nonzero, equivalently iff the actual ordinary-coordinate Jost Wronskian is nonzero. A zero is equivalent to a nonzero weighted L2 null vector.
* The proof uses a nuclear Fredholm alternative via finite-rank norm approximation, the exact rank-one correction of the causal Volterra inverse, and two bounded cutoff multipliers on complementary half-lines. Both kernel tails have arbitrarily small operator norm. Null vectors transfer in both directions without invoking a globally bounded exponential similarity.
* The final declarations apply the criteria to every normalized Eulerian order, in addition to the general admissible profiles.

Zero wave number has its own static certificate. The lower half-plane with exponential growth is not covered. No unweighted self-adjoint Hamiltonian domain theorem, physical traversability, or stability is implied. All semantic rows are pinned to the source edition.
