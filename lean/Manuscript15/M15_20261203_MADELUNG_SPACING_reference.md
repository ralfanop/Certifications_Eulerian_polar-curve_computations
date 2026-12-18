# M15 — 2026-12-03 MADELUNG_SPACING reference
Archive: Manuscript_15_20261203_MADELUNG_SPACING(1).zip
- 15.tex SHA-256: 5dd8ca4657a1544142a5cfc21c1ac8ed94865a42b9ae4b86d11996f40f174dcd
- 15.pdf SHA-256: 2ed78ef5031b6c2481c5b9117fb84251114527c764fe86885cdd6d21d9385767

Compared against THEORY_FIRST: exactly one new equation label, eq:madelung-general-lattice, printed (426), PDF page 92. Subsequent numbers shift by one. Other edits are display spacing. Earlier numerical expressions remain unchanged; PR #1005 Arb run refers to the prior edition, not these new hashes. This PR defines the general punctured lattice sum and proposes kernel proofs of positivity, sign parity and exact finite shell regrouping. The complex tsum is a total Lean expression; its agreement with an absolutely convergent series in Re(s)>n/2, the Jacobi four-square coefficient theorem, infinite regrouping, eta factorization and analytic continuation at s=1 remain explicit open obligations. No manuscript edits.
