# M15 v639 — absolute logarithmic profiles on translated outgoing rays

Lean / Mathlib v4.19.0. Successor to v607O, unchanged 639-page manuscript M15_639_Riemann_Fricke.zip. Four semantic rows and all five edition anchors retain source hashes, labels and pages. No manuscript upload or modification.

## Absolute profile germs

For a fixed real shift y with phase one (in particular each integer deck shift), normalize the complex proper distance and its derivative by their real-axis counterparts. Their rational/analytic germs in the inverse generator x encode the complete algebraic tail; the discrepancy is flat at every power of x. The relative Jacobian includes the square-root factor and is not replaced by the distance ratio. The full physical source is the fourth-power distance-weighted potential with the relative Jacobian. Its germ is the shifted normalized Eulerian potential germ multiplied by the Jacobian germ and the inverse fourth power of the distance-ratio germ. It is valid also at c=1/2.

The change of variable to the logarithm of the real proper distance gives actual inverse-log/iterated-log layers, whose polynomials have degree at most their order. Uniqueness identifies the canonical arrays, independent of moving frequency. Evaluating them at ell+log(max(1,v)) gives uniform errors on the entire scaled ray of at most ell^(-L) for arbitrary prescribed L. General weighted moving Taylor and causal nonlinear kernel/source stability estimates are also proved. The integrated phase is reconstructed from the exact scaled Jacobian; its stability is controlled for Jacobians with positive real part. The nonlinear radial recursion is evaluated using these approximated profiles, with a uniform error H_i/ell^(L+1) for each radial index i, for arbitrary L. The outgoing endpoint uses the finite radial sum, with mixed error E*(1/d^2)^(N+1)+H/ell^(L+1).

## Transport

The exact connector and global transfer remain available from the predecessor audits. This block does not yet certify the transfer of the new absolute-profile approximation through that connector.

## Remaining semantic boundary

A fully separated absolute coefficient array of the nonlinear radial sectors and the complete global Jost threshold matching are not claimed. The constants here can depend on the sheet. Uniformity across unbounded windings at a fixed unweighted order is not inferred.

A complete transfer of the absolute mixed threshold coefficients to global Jost ratios and the weighted resolvent, including a jointly uniform mixed threshold remainder across sheets, remains open in this audit.

## Local replay

- 59 named theorems in 12 new proof modules.
- 570 source modules in the audited dependency closure.
- Exact source hashes and all named kernel dependencies checked; only propext, Classical.choice and Quot.sound permitted.
- No admitted proofs in new modules.
