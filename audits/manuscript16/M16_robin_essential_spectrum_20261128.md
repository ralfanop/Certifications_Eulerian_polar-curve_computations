# M16 v16.5 §14.2, Proposition 14.2: Weyl spectrum `[c, ∞)` of `H_D` and `H_R` (essential-spectrum preservation) — 28 Nov 2026

Scope: Manuscript 16 only. The LaTeX source is not modified. Manuscripts 11–15 are not touched.
Toolchain: Lean `v4.35.0-rc3`, Mathlib `0272bbe1c093d038d7257ab15306abd58245f9ff`.
New file: `lean/Manuscript16/RobinDirichletEssentialSpectrum20261128.lean` (78 audited declarations). It imports
`Mathlib`, `Manuscript16.RobinDirichletSimplePole20261128` (#715) and
`Manuscript16.RobinDirichletEssentialSelfAdjoint20261128` (#756), hence the eleven merged Robin–Dirichlet modules
of #603–#756, all unchanged in `main` = `a139316c387d338024739d1ca75443531eb91972` (branch base, merge of #756) and
not re-proved.

## Starting point

The audit note of 16 Nov 2026 (`audits/Manuscript16_v16_5_RobinResolventRankOne_20261116.md`) lists
"essential-spectrum preservation" among the Lean obligations of Proposition 14.2, and the register
`audits/M16_M17_exact_head_audit_20261124.md` lists "the essential spectrum `[c, ∞)`" as still open after #715
and #716. #715 proved that `H_D − t` (every real `t < c`) and `H_R − t` (every real `t < c`, `t ≠ t₀`) have bounded
inverses, that the eigenvalues of `H_R` below `c` are exactly `{t₀}` and that the pole at `t₀` is simple; nothing
was proved at or above `c`. No open PR touches Manuscript 16 or 17 (checked 28 Nov 2026, 21:55 UTC through the
REST API: the open PRs #754, #745, #720, #679, #584, #474, #394 concern Manuscripts 11–15 or `SharedCore`; none of
their files lies under `lean/Manuscript16`, `lean/Manuscript17`, `numerics/arb/m16*`, `numerics/arb/m17*`,
`audits/M16_M17*` or has `M16`, `M17`, `Fefferman`, `Cassini` in its path).

## Statements

`c = ‖κ‖²`, `β > 0`, `t₀ = c − β²`, `L2 = L²((0,∞); ℂ)`, `H_D = t₁ + K_D(a₁)⁻¹`, `H_R = t₁ + K_R(a₁)⁻¹` for a fixed
level `t₁ < t₀`, `a₁ = √(c − t₁)`; `σ = Real.smoothTransition`.

| Declaration | Statement |
|---|---|
| `IsWeylSeq`, `weylSpectrum` | for `T : E →ₗ.[ℂ] E` (Mathlib `LinearPMap`): a **singular Weyl sequence** at `λ ∈ ℂ` is an orthonormal sequence `uₙ ∈ dom T` with `‖T uₙ − λ uₙ‖ → 0`; `weylSpectrum T` is the set of `λ` admitting one |
| `not_mem_weylSpectrum_of_leftInverse` | a bounded `S` with `S(T u − λ u) = u` on `dom T` excludes `λ` |
| `inner_map_symm_of_isSelfAdjoint`, `abs_im_mul_norm_sq_le`, `not_mem_weylSpectrum_of_im_ne_zero` | a self-adjoint `T` is symmetric; for symmetric `T`, `|Im λ| ‖u‖² ≤ ‖u‖ ‖T u − λ u‖`; no non-real `λ` is in the Weyl spectrum |
| `tendsto_inner_of_orthonormal` | Bessel: `⟪uₙ, e⟫ → 0` for every orthonormal sequence |
| `not_mem_weylSpectrum_of_simple_pole` | **simple pole**: if `R(t)` is a bounded left inverse of `T − t` on `dom T` for every `t ≠ t₀` near `t₀` and `‖R(t) + (t − t₀)⁻¹ Q‖` is bounded there, `Q x = ⟪e, x⟫ e`, then `t₀ ∉ weylSpectrum T` (from `uₙ − ⟪e, uₙ⟫ e = R(t) gₙ − (t − t₀) R_reg(t) uₙ`, `gₙ = (T − t₀) uₙ`, with `|t − t₀| ‖R_reg(t)‖ ≤ 1/2`) |
| `st1_bounded`, `st2_bounded`, `abs_st_le` | `σ'`, `σ''` bounded, `|σ| ≤ 1` |
| `bump`, `bump1`, `bump2`, `hasDerivAt_bump`, `hasDerivAt_bump1`, `contDiff_bump` | plateau bump `η_L(z) = σ(z − L) σ(2L − z)`, `C²`, with explicit `η_L'`, `η_L''` |
| `bump_eq_zero_of_le`, `bump_eq_zero_of_ge`, `bump_eq_one`, `abs_bump1_le`, `abs_bump2_le`, `bump1_bump2_eq_zero` | `η_L = 0` outside `[L, 2L]`, `η_L = 1` on `[L + 1, 2L − 1]`, `|η_L'| ≤ 2M₁`, `|η_L''| ≤ 2M₂ + 2M₁²` independently of `L`, `η_L' = η_L'' = 0` outside `[L, L + 1] ∪ [2L − 1, 2L]` |
| `phiC`, `phiS`, `phiC1`, `phiS1`, `phiC2`, `phiS2`, `hasDerivAt_*`, `deriv_*`, `deriv2_*` | `φ_c = η_L cos(k·)`, `φ_s = η_L sin(k·)` and their first two derivatives |
| `isTest_phiC`, `isTest_phiS`, `phiC_zero`, `phiS_zero`, `deriv_phiC_zero`, `deriv_phiS_zero` | `φ_c`, `φ_s` are `C²` with compact support (`IsTest` of #610) and vanish to first order at `0` for `L > 0`: they lie in the Dirichlet **and** in the Robin core |
| `defect_C`, `defect_S`, `abs_defect_le`, `norm_defect_le` | `−φ_c'' − k²φ_c = −η_L'' cos(k·) + 2k η_L' sin(k·)`, `−φ_s'' − k²φ_s = −η_L'' sin(k·) − 2k η_L' cos(k·)`; the complex defect is bounded by `2B_k 1_{S_L}`, `B_k = 2M₂ + 2M₁² + 4|k|M₁`, `S_L = [L, L + 1] ∪ [2L − 1, 2L]` |
| `wvec`, `wvec_ae`, `norm_wfun`, `sqrt_le_norm_wvec` | `w_L = φ_c + i φ_s ∈ L²(0,∞)`, `|w_L| = η_L` pointwise, **`‖w_L‖ ≥ √(L − 2)`** (`L ≥ 2`, Mathlib `indicatorConstLp`) |
| `ActsOnTests`, `wvec_mem_and_defect_le` | if `T` acts as `−d²/dz² + c` on the real test functions vanishing to first order at `0`, then `w_L ∈ dom T` and **`‖T w_L − (c + k²) w_L‖ ≤ 2√2 B_k`** (`L ≥ 2`) |
| `scale`, `three_le_scale`, `two_mul_scale_le`, `bump_scale_eq_zero`, `inner_wvec_scale`, `norm_wvec_scale_pos`, `tendsto_inv_sqrt_scale` | `L_n = 3 · 2ⁿ`: `η_{L_m} η_{L_n} = 0` for `m ≠ n`, `⟪w_{L_m}, w_{L_n}⟫ = 0`, `(L_n − 2)^{−1/2} → 0` |
| `mem_weylSpectrum_of_actsOnTests` | **every real `λ ≥ c` is in the Weyl spectrum** of such a `T`: `k = √(λ − c)`, `uₙ = w_{L_n}/‖w_{L_n}‖` orthonormal in `dom T`, `‖(T − λ) uₙ‖ ≤ 2√2 B_k (L_n − 2)^{−1/2} → 0` |
| `HD_actsOnTests`, `HR_actsOnTests` | `H_D`, `H_R` act as `−d²/dz² + c` on these test functions (`HD_core`, `HR_core` of #611) |
| `prop14_2_essential_spectrum` | **manuscript form**: `weylSpectrum H_D = weylSpectrum H_R = [c, ∞) ⊂ ℂ`; for real `λ`, `H_D − λ` has a bounded left inverse on `dom H_D` iff `λ < c`; `H_R − λ` has a bounded left inverse on `dom H_R` iff `λ < c` and `λ ≠ t₀` |

So the rank-one perturbation `(H_R − t)⁻¹ − (H_D − t)⁻¹ = (a − β)⁻¹ |v_a⟩⟨v_a|` (#603) preserves the Weyl spectrum,
the simple eigenvalue `t₀` of `H_R` (#659, #715) is not in it, and every real `λ ≥ c` lies in the spectrum of both
operators (no bounded inverse of `H − λ`). With #715 (bounded two-sided inverses below `c`): the real spectrum of
`H_D` is `[c, ∞)` and the real spectrum of `H_R` is `{t₀} ∪ [c, ∞)`.

## Method

The Weyl sequences are spread plateau bumps times `e^{ikz}`: on the plateau `[L + 1, 2L − 1]` the vector `w_L` has
modulus one, so `‖w_L‖² ≥ L − 2`, while the defect `(−d²/dz² + c − λ) w_L = e^{ikz}(−η_L'' − 2ik η_L')` is supported
on the two edges of length one with an `L`-independent bound. The supports `[3 · 2ⁿ, 6 · 2ⁿ]` meet only at points
where both bumps vanish. Real `λ < c` are excluded through the bounded inverses of #715; non-real `λ` through
`|Im ⟪u, (T − λ) u⟫| = |Im λ| ‖u‖²`; `t₀` for `H_R` through the bounded regular part of #715 and Bessel's
inequality.

## Published results cited, not re-proved

- **Weyl's criterion** for self-adjoint operators: the essential spectrum `σ(T) \ σ_disc(T)` is the set of `λ`
  admitting an orthonormal sequence `uₙ ∈ dom T` with `‖(T − λ) uₙ‖ → 0` (e.g. Reed–Simon, *Methods of Modern
  Mathematical Physics*, Vol. I, §VII.3 and Vol. IV, §XIII.4; precise statement still to be located). It identifies
  `weylSpectrum` with the essential spectrum, so that `σ_ess(H_D) = σ_ess(H_R) = [c, ∞)`. The essential spectrum of
  an unbounded operator is not defined in Mathlib at the pinned commit; the Lean statements are about
  `weylSpectrum` as defined in the file.

## Not claimed

- `σ(H_D) = [c, ∞)` and `σ(H_R) = {t₀} ∪ [c, ∞)` as subsets of `ℂ`: the bounded inverse of `H − λ` for non-real `λ`
  (surjectivity of `H − λ`) is not proved here; only the Weyl spectrum is determined on all of `ℂ`, and the real
  resolvent set through left inverses (two-sided inverses below `c`: #715).
- Absence of embedded eigenvalues in `[c, ∞)`; absolutely continuous spectrum.
- The identification of `H_D`, `H_R` with the `H²(0,∞)` realisations; the kernel identity
  `K_R(a) f = ∫ G_R(·,w) f(w) dw` for `a < β`; Schatten-ideal membership; any Maxwell identification.
- The correspondence with the printed Proposition 14.2 of `16.tex` (source not in the repository).

## Verification

Local (pinned toolchain `v4.35.0-rc3`, Mathlib `0272bbe1`, Mathlib cache): the eleven imported modules recompiled in
dependency order with exit 0; the new module compiled with exit 0, no error and no warning; the audit step of the
workflow replayed on the local logs: `SUCCESS: 78 declarations ( 35 wrapped lists ) and 409 imported reports ( 103
wrapped lists ); standard axioms only` (each report limited to `propext`, `Classical.choice`, `Quot.sound`).
Certifying run: the exact-head job of `.github/workflows/m16-robin-essential-spectrum-20261128.yml` on the PR head
(checkout of the exact head, toolchain and Mathlib pin checked, compilation of the 11 imported modules and of the new
module, failure on any error, warning, `sorryAx` or `Lean.ofReduceBool` in the new module, `#print axioms` audit of
all 78 + 409 reports with wrapped lists, artifacts). Not yet run when this record was written.
