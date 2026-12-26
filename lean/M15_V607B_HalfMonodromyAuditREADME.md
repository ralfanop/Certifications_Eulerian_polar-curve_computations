# M15 v607 — exceptional nonlinear monodromy and complete normalized period classification

40 new named theorems in 7 proof modules. Exact source closure: 398 modules. Lean/Mathlib v4.19.0. The same 607-page manuscript as PR #1356 is retained, with unchanged TeX, PDF and ZIP hashes. No manuscript edits.

For k>0 and n>1 at c=1/2, let a=2nk, beta_half=-2(n-1)/a^4, d(x) be real proper distance and U its inverse. The uniform exceptional tail z^2 H(z)^4 P(z) -> beta_half supplies a new scaled weight. The horizontal rays have the same limiting integral, after multiplying the cubic normalization by x^2. The nonlinear horizontal error is O(d^-5), and x/d -> 0. Uniform nonlinear connector control on every fixed winding arc gives its full limit (4/3) beta_half j 2*pi*i. These limits are applied to the actual moving families, whose existence and global matching were established in PR #1356.

For any integers i,j and q=ir, r -> 0+, the actual center cross-determinant Delta_{i,j}(r) satisfies

    [U(1/r)]^2 Delta_{i,j}(r)/r^3 -> -(4/3) beta_half (j-i) 2*pi*i.

In ordinary logarithmic coordinates the exact leading coefficient is

    log(1/r)^2 Delta_{i,j}(r)/r^3
        -> (8/3)(n-1)/a^2 (j-i) 2*pi*i.

The coefficient is nonzero for distinct sheets. Therefore the period subgroup is {0}, both scalar Jost ratios distinguish sheets, and no nontrivial finite sheet period exists. For every normalized positive-order Eulerian generator and every complex coupling, the period subgroup is Z exactly when n=1 and c=1/2 (the free Ellis case), and {0} otherwise. The period subgroup is for the actual meromorphic projective Green kernel, by the previously established global deck equivalence.

Scope: the formal classification concerns the logarithmic deck group. It does not claim the all-order scalar logarithmic expansions or the all-order operator-norm logarithmic expansion, nor a maximality statement about arbitrary extensions beyond this cover. The five source anchors remain partial semantic correspondences rather than blanket certification of the manuscript.
