# M15: actual Eulerian distorted-end Jost waves

This delta contains **130 named theorems** in 15 modules. The audit checks the exact source dependency closure and the permitted Lean axioms. Lean and Mathlib are pinned to v4.19.0. The supplied 590-page source M15_590_Figure44_Agnesi(2).zip has 15.tex SHA256 65eea8b0f58922ce1f5a8cd8736469eaefb62f2447d9ac7eb9391bea8eec1897.

* General ordered Volterra kernel: finite-measure factorial bounds, convergent iterative series, integral equation, bounded uniqueness and normalization.
* Positive Eulerian end: exact shifted Jacobian asymptotic ratio exp(2 i n k y), a nonempty lower-half-plane frequency sector with nonnegative projected coordinate increments, and exact complex proper-distance increments.
* The full complex potential times the complex Jacobian has finite absolute mass. The constructed series solves the exact normalized Jost equation; no artificial finite cutoff of the outgoing infinite tail is used.
* The wave and its proper-distance momentum solve the exact Schrödinger first-order system on the distorted tail. Both outgoing normalizations hold, including the momentum limit i q. Reflection constructs the negative-end wave and momentum with outgoing limit -i q, and each wave is nonzero.
* The tail germ is independent of the clamping point. The infinite-rectangle identity for a bounded holomorphic multiplier and the full Eulerian weighted mass has no residual connector at infinity. At zero distortion, changing the integration variable by the strictly increasing real proper distance identifies the constructed wave and momentum with the previously certified physical Jost solution for the full potential.

**Remaining gap:** The nonzero-distortion overlap with the analytic continuation of the physical solutions, and their holomorphic dependence on the spectral parameter, still require proof. No unconditional lower-half-plane resonance pole identification, existence/count of poles, or operator-valued meromorphic resolvent continuation is claimed. The manuscript itself has not been modified.
