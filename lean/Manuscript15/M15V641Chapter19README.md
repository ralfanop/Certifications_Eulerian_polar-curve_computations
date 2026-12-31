# M15, v641 Editorial Revision 8 — Chapter 19, batch 1

## Canonical source

Archive SHA-256: `250da69f64913c5adc2347e7be0f5de8ba716cbeea066e1d75aa56dd6f089fbf`.
The two uploaded copies on 2026-12-27 are byte-identical.
`RieszAgnesi.tex` SHA-256: `5aa89e42032b90d652e4fe384be288f61d095d3181cce53bff4e79b3c6397a5f`.
`15.aux` SHA-256: `517fca79f12a7d35093a706a088ac432ef832f8e8e6b489ca6b902b8f3a67100`.
The complete Chapter 19 inventory comprises propositions/lemmas/theorems/
corollaries 19.1–19.21 and equations 2412–2538 inclusive (127 labels), pp. 545–573.
The source is not included.

## Verified locally

Lean 4.19.0 (6caaee842e94), Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
Two files: 52 theorems, 13 definitions, all 65 declarations audited at the kernel.
Only propext, Classical.choice and Quot.sound; no sorry, admit, custom axioms
or native_decide. The explicitly retained regularity assumption in
adjacent_ratio_regular produces one unused-variable linter advisory.

The geometric and algebraic parts include the exact cylinder deficit, uniqueness
of the radius maximum, the Fricke involution and volume discriminant, rational
Legendre J product and lower bound, closed Catalan and Lehmer forms and exact
apex values. The second module proves the signed circle defect, the inverse of
the rational quotient, and an iff with Mathlib's actual RiemannHypothesis.

**Scope:** no proof of the Riemann hypothesis is claimed. The analytic
identification of the rational quotient with actual leading Laurent moments,
meromorphic continuation, Mellin convergence and nonvanishing, the theta
transformation, geometric measure identifications and the Catalan/Lehmer
power-series identifications are distinct pending obligations. The register
marks 34 entries as partial Lean correspondence, 2 as numeric, and the
remaining 112 as not assessed in this batch, not as unproved in the repository.
No completed chapter- or proposition-level semantic correspondence is declared.

## Numerical layer

python-flint 0.9.0: six algebraic/logarithmic values and two direct modular
function evaluations at 3,600,000 bits and 1,000,001 fixed decimal places.
Each scaled ball is strictly inside one integer rounding cell. The hash is
of the decimal representation of the unique scaled rounding integer (no
million-digit output needs to be committed). The two independent lambda
evaluations have identical hashes; lambda and j agree with their respective
algebraic values to absolute error less than 10^(-1000001). Imaginary part
bounds use the same tolerance. This is an enclosure check, not an analytic
proof of equality. For the two 14-place printed ordinates only, Arb
zeta_zero(1) was evaluated at 256 bits and both truncation cells were checked.

## Replay

With the pinned Lean/Mathlib environment available:
```sh
lake env lean M15V641Chapter19.lean
lake env lean M15V641Chapter19Circle.lean
python -m pip install python-flint==0.9.0
python M15V641Chapter19Arb.py
```
The script writes arb_results.json in the working directory; compare with the
committed M15V641Chapter19Arb.json. The CSV is a batch-local source inventory,
not a replacement for existing cumulative semantic registries.
