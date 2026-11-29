import Mathlib
import Manuscript16.RobinDirichletSimplePole20261128
import Manuscript16.RobinDirichletEssentialSelfAdjoint20261128

/-!
# M16 v16.5 §14.2, Proposition 14.2: Weyl spectrum `[c, ∞)` of `H_D` and `H_R` (essential-spectrum preservation)

Setting of #603–#756: `c = ‖κ‖²`, `β > 0`, `t₀ = c − β²`, `L2 = L²((0,∞); ℂ)`; `H_D = t₁ + K_D(a₁)⁻¹`,
`H_R = t₁ + K_R(a₁)⁻¹` for one fixed level `t₁ < t₀`, `a₁ = √(c − t₁)` (self-adjoint, #611; independent
of the level, #632, #715; the unique self-adjoint realisations of `−d²/dz² + c` containing the
Dirichlet, resp. Robin, core, #756).  #715 proved: for every real `t < c` the operator
`K_D(√(c − t))` is the bounded inverse of `H_D − t`; for every real `t < c`, `t ≠ t₀`, the operator
`K_R(√(c − t))` is the bounded inverse of `H_R − t`; the eigenvalues of `H_R` below `c` are exactly
`{t₀}` and the pole at `t₀` is simple with residue `−Q`.  The audit note of 16 Nov 2026 lists the
"essential-spectrum preservation" among the Lean obligations of Proposition 14.2, and the register
lists "the essential spectrum `[c, ∞)`" as still open after #756.  This file proves:

* Part A (abstract, any operator `T : E →ₗ.[ℂ] E` on a complex inner product space): definition of a
  **singular Weyl sequence** (`IsWeylSeq`: an orthonormal sequence `uₙ ∈ dom T` with
  `‖T uₙ − λ uₙ‖ → 0`) and of the **Weyl spectrum** `weylSpectrum T` (the set of `λ ∈ ℂ` admitting
  one); a bounded left inverse of `T − λ` on `dom T` excludes `λ` (`not_mem_weylSpectrum_of_leftInverse`);
  for symmetric `T`, `|Im λ| ‖u‖² ≤ ‖u‖ ‖T u − λ u‖`, so no non-real `λ` is in the Weyl spectrum
  (`not_mem_weylSpectrum_of_im_ne_zero`); Bessel's inequality gives `⟪uₙ, e⟫ → 0`; and a real
  **simple pole** `t₀` — bounded left inverses `R(t)` of `T − t` on a punctured neighbourhood of `t₀`
  with `‖R(t) + (t − t₀)⁻¹ |e⟩⟨e|‖` bounded there — is not in the Weyl spectrum
  (`not_mem_weylSpectrum_of_simple_pole`).
* Part B (explicit Weyl sequences): with `σ = Real.smoothTransition`, the plateau bump
  `η_L(z) = σ(z − L) σ(2L − z)` (support `[L, 2L]`, `η_L = 1` on `[L + 1, 2L − 1]`, `η_L'`, `η_L''`
  bounded independently of `L` and supported in `[L, L + 1] ∪ [2L − 1, 2L]`); for `k ≥ 0` the
  `C²` compactly supported real functions `η_L cos(k·)`, `η_L sin(k·)` vanish to first order at `0`,
  hence lie in both the Dirichlet and the Robin core; `w_L = η_L cos(k·) + i η_L sin(k·)` satisfies
  `‖w_L‖ ≥ √(L − 2)` and `‖(−d²/dz² + c − (c + k²)) w_L‖ ≤ 2√2 B_k`; for `L_n = 3 · 2ⁿ` the vectors
  `w_{L_n}/‖w_{L_n}‖` are orthonormal (disjoint supports).  Hence **every operator acting as
  `−d²/dz² + c` on the test functions vanishing to first order at `0` has every real `λ ≥ c` in its
  Weyl spectrum** (`mem_weylSpectrum_of_actsOnTests`).
* Part C, manuscript form `prop14_2_essential_spectrum`: **`weylSpectrum H_D = weylSpectrum H_R = [c, ∞)`**
  (as subsets of `ℂ`); for real `λ`, `H_D − λ` has a bounded left inverse on `dom H_D` iff `λ < c`;
  `H_R − λ` has a bounded left inverse on `dom H_R` iff `λ < c` and `λ ≠ t₀`.  In particular the
  rank-one perturbation of the resolvent (#603) preserves the Weyl spectrum, the isolated eigenvalue
  `t₀` of `H_R` does not belong to it, and every real `λ ≥ c` is in the spectrum of both operators.

Published results cited, not re-proved: **Weyl's criterion** for self-adjoint operators (the essential
spectrum `σ(T) \ σ_disc(T)` is the set of `λ` admitting an orthonormal sequence `uₙ ∈ dom T` with
`‖(T − λ) uₙ‖ → 0`; e.g. Reed–Simon, *Methods of Modern Mathematical Physics*, Vol. I, §VII.3, and
Vol. IV, §XIII.4; precise statement still to be located), which identifies `weylSpectrum` with the
essential spectrum, so that `σ_ess(H_D) = σ_ess(H_R) = [c, ∞)`.  The essential spectrum of an
unbounded operator is not defined in Mathlib at the pinned commit.

Not claimed: `σ(H_D) = [c, ∞)` and `σ(H_R) = {t₀} ∪ [c, ∞)` as subsets of `ℂ` (the bounded inverse
of `H − λ` for non-real `λ` is not proved here; for real `λ` see Part C); absence of embedded
eigenvalues in `[c, ∞)`; the `H²(0,∞)` realisations; the kernel identity for `a < β`;
Schatten-ideal membership; any Maxwell identification; the correspondence with the printed
Proposition 14.2 of `16.tex` (source not in the repository).
-/

namespace Manuscript16.RobinDirichletEssentialSpectrum

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal ComplexInnerProductSpace
open Manuscript16.RobinDirichletRankOne Manuscript16.RobinDirichletL2Bounded
  Manuscript16.RobinDirichletWeakResolvent Manuscript16.RobinDirichletRealisation
  Manuscript16.RobinDirichletPole Manuscript16.RobinDirichletBoundState
  Manuscript16.RobinDirichletSimplePole Manuscript16.RobinDirichletEssentialSelfAdjoint

noncomputable section

/-! ### Part A: Weyl sequences of an operator on a complex inner product space -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A **singular Weyl sequence** of `T` at `λ`: an orthonormal sequence `uₙ` in `dom T` with
`‖T uₙ − λ uₙ‖ → 0`. -/
def IsWeylSeq (T : E →ₗ.[ℂ] E) (lam : ℂ) (u : ℕ → T.domain) : Prop :=
  Orthonormal ℂ (fun n => (u n : E)) ∧
    Tendsto (fun n => ‖T (u n) - lam • (u n : E)‖) atTop (𝓝 0)

/-- The **Weyl spectrum** of `T`: the `λ ∈ ℂ` admitting a singular Weyl sequence. -/
def weylSpectrum (T : E →ₗ.[ℂ] E) : Set ℂ := {lam | ∃ u, IsWeylSeq T lam u}

/-- A bounded left inverse of `T − λ` on `dom T` excludes `λ` from the Weyl spectrum. -/
theorem not_mem_weylSpectrum_of_leftInverse {T : E →ₗ.[ℂ] E} {lam : ℂ} (S : E →L[ℂ] E)
    (hS : ∀ u : T.domain, S (T u - lam • (u : E)) = u) : lam ∉ weylSpectrum T := by
  rintro ⟨u, hON, hlim⟩
  have h1 : ∀ n, (1 : ℝ) ≤ ‖S‖ * ‖T (u n) - lam • (u n : E)‖ := by
    intro n
    have hn : ‖(u n : E)‖ = 1 := hON.1 n
    have h := S.le_opNorm (T (u n) - lam • (u n : E))
    rw [hS (u n), hn] at h
    exact h
  have hlim' : Tendsto (fun n => ‖S‖ * ‖T (u n) - lam • (u n : E)‖) atTop (𝓝 0) := by
    simpa using hlim.const_mul ‖S‖
  have := ge_of_tendsto hlim' (Eventually.of_forall h1)
  linarith

/-- A self-adjoint operator is symmetric on its domain. -/
theorem inner_map_symm_of_isSelfAdjoint [CompleteSpace E] {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T) :
    ∀ x y : T.domain, ⟪T x, (y : E)⟫ = ⟪(x : E), T y⟫ := by
  have hTT : T.adjoint = T := hT
  have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
  rw [hTT] at h
  exact fun x y => h x y

/-- For a symmetric operator: `|Im λ| ‖u‖² ≤ ‖u‖ ‖T u − λ u‖`. -/
theorem abs_im_mul_norm_sq_le {T : E →ₗ.[ℂ] E}
    (hsym : ∀ x y : T.domain, ⟪T x, (y : E)⟫ = ⟪(x : E), T y⟫) (lam : ℂ) (u : T.domain) :
    |lam.im| * ‖(u : E)‖ ^ 2 ≤ ‖(u : E)‖ * ‖T u - lam • (u : E)‖ := by
  have hreal : (⟪(u : E), T u⟫).im = 0 := by
    have h := hsym u u
    rw [← inner_conj_symm] at h
    exact Complex.conj_eq_iff_im.mp h
  have him : (⟪(u : E), T u - lam • (u : E)⟫).im = -(lam.im * ‖(u : E)‖ ^ 2) := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, hreal,
      Complex.mul_im]
    simp [sq]
  calc |lam.im| * ‖(u : E)‖ ^ 2 = |(⟪(u : E), T u - lam • (u : E)⟫).im| := by
        rw [him, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖(u : E)‖)]
    _ ≤ ‖⟪(u : E), T u - lam • (u : E)⟫‖ := Complex.abs_im_le_norm _
    _ ≤ ‖(u : E)‖ * ‖T u - lam • (u : E)‖ := norm_inner_le_norm _ _

/-- For a symmetric operator, no non-real `λ` is in the Weyl spectrum. -/
theorem not_mem_weylSpectrum_of_im_ne_zero {T : E →ₗ.[ℂ] E}
    (hsym : ∀ x y : T.domain, ⟪T x, (y : E)⟫ = ⟪(x : E), T y⟫) {lam : ℂ} (hlam : lam.im ≠ 0) :
    lam ∉ weylSpectrum T := by
  rintro ⟨u, hON, hlim⟩
  have h1 : ∀ n, |lam.im| ≤ ‖T (u n) - lam • (u n : E)‖ := by
    intro n
    have hn : ‖(u n : E)‖ = 1 := hON.1 n
    have h := abs_im_mul_norm_sq_le hsym lam (u n)
    rw [hn] at h
    simpa using h
  have := ge_of_tendsto hlim (Eventually.of_forall h1)
  exact hlam (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))

/-- Bessel: for an orthonormal sequence, `⟪uₙ, e⟫ → 0`. -/
theorem tendsto_inner_of_orthonormal {u : ℕ → E} (hu : Orthonormal ℂ u) (e : E) :
    Tendsto (fun n => ⟪u n, e⟫) atTop (𝓝 0) := by
  have h0 := (hu.inner_products_summable (x := e)).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (Real.continuous_sqrt.tendsto 0).comp h0
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h

/-- **A simple pole is not in the Weyl spectrum.**  If `R(t)` is a bounded left inverse of `T − t`
on `dom T` for every `t ≠ t₀` near `t₀` and `‖R(t) + (t − t₀)⁻¹ Q‖` stays bounded there, where
`Q x = ⟪e, x⟫ e`, then `t₀` admits no singular Weyl sequence. -/
theorem not_mem_weylSpectrum_of_simple_pole {T : E →ₗ.[ℂ] E} {t₀ : ℝ} {R : ℝ → E →L[ℂ] E}
    {Q : E →L[ℂ] E} {e : E} (hQ : ∀ x, Q x = ⟪e, x⟫ • e)
    (hR : ∀ᶠ t in 𝓝[≠] t₀, ∀ u : T.domain, R t (T u - (t : ℂ) • (u : E)) = u)
    (hC : ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] t₀, ‖R t + (((t - t₀)⁻¹ : ℝ) : ℂ) • Q‖ ≤ C) :
    (t₀ : ℂ) ∉ weylSpectrum T := by
  obtain ⟨C, hC⟩ := hC
  rintro ⟨u, hON, hlim⟩
  set δ : ℝ := (2 * (|C| + 1))⁻¹ with hδ
  have hδpos : 0 < δ := by positivity
  have hnear : ∀ᶠ t in 𝓝[≠] t₀, |t - t₀| < δ := by
    apply nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds t₀ hδpos] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  obtain ⟨t, hRt, hCt, htd, hne⟩ :=
    (hR.and (hC.and (hnear.and (eventually_mem_nhdsWithin (a := t₀) (s := {t₀}ᶜ))))).exists
  have hs0 : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
  have hsC : |t - t₀| * C ≤ 1 / 2 := by
    calc |t - t₀| * C ≤ |t - t₀| * (|C| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (abs_nonneg _)
      _ ≤ δ * (|C| + 1) := mul_le_mul_of_nonneg_right htd.le (by positivity)
      _ = 1 / 2 := by rw [hδ]; field_simp
  set Rreg : E →L[ℂ] E := R t + (((t - t₀)⁻¹ : ℝ) : ℂ) • Q with hRreg_def
  have hRreg : ∀ x, Rreg x = R t x + (((t - t₀)⁻¹ : ℝ) : ℂ) • (⟪e, x⟫ • e) := by
    intro x
    rw [hRreg_def, add_apply, smul_apply, hQ]
  -- the key estimate for every `n`
  have hkey : ∀ n, (1 : ℝ) ≤ ‖R t‖ * ‖T (u n) - (t₀ : ℂ) • (u n : E)‖ + 1 / 2 +
      ‖⟪(u n : E), e⟫‖ * ‖e‖ := by
    intro n
    have hn : ‖(u n : E)‖ = 1 := hON.1 n
    set g : E := T (u n) - (t₀ : ℂ) • (u n : E) with hg
    have hdec : T (u n) - (t : ℂ) • (u n : E) = g + ((t₀ : ℂ) - t) • (u n : E) := by
      rw [hg, sub_smul]
      abel
    have h1 : (u n : E) = R t g + ((t₀ : ℂ) - t) • R t (u n : E) := by
      rw [← map_smul, ← map_add, ← hdec, hRt (u n)]
    have hts : ((t₀ : ℂ) - t) = -(((t - t₀ : ℝ)) : ℂ) := by
      push_cast
      ring
    have hss : (((t - t₀ : ℝ)) : ℂ) * (((t - t₀)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one]
    have hid : (u n : E) - ⟪e, (u n : E)⟫ • e =
        R t g - (((t - t₀ : ℝ)) : ℂ) • Rreg (u n : E) := by
      rw [hRreg, smul_add, smul_smul, hss, one_smul]
      nth_rewrite 1 [h1]
      rw [hts, neg_smul]
      abel
    have hRreg_le : ‖Rreg‖ ≤ C := hCt
    have hnorm : ‖(u n : E) - ⟪e, (u n : E)⟫ • e‖ ≤ ‖R t‖ * ‖g‖ + 1 / 2 := by
      rw [hid]
      calc ‖R t g - (((t - t₀ : ℝ)) : ℂ) • Rreg (u n : E)‖
          ≤ ‖R t g‖ + ‖(((t - t₀ : ℝ)) : ℂ) • Rreg (u n : E)‖ := norm_sub_le _ _
        _ ≤ ‖R t‖ * ‖g‖ + |t - t₀| * C := by
          gcongr
          · exact (R t).le_opNorm g
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            gcongr
            calc ‖Rreg (u n : E)‖ ≤ ‖Rreg‖ * ‖(u n : E)‖ := Rreg.le_opNorm _
              _ = ‖Rreg‖ := by rw [hn, mul_one]
              _ ≤ C := hRreg_le
        _ ≤ ‖R t‖ * ‖g‖ + 1 / 2 := by linarith
    have hlow : 1 - ‖⟪(u n : E), e⟫‖ * ‖e‖ ≤ ‖(u n : E) - ⟪e, (u n : E)⟫ • e‖ := by
      have h := norm_sub_norm_le (u n : E) (⟪e, (u n : E)⟫ • e)
      rw [hn, norm_smul, norm_inner_symm] at h
      exact h
    linarith
  have hlimR : Tendsto (fun n => ‖R t‖ * ‖T (u n) - (t₀ : ℂ) • (u n : E)‖ + 1 / 2 +
      ‖⟪(u n : E), e⟫‖ * ‖e‖) atTop (𝓝 (‖R t‖ * 0 + 1 / 2 + 0 * ‖e‖)) := by
    have hin := (tendsto_inner_of_orthonormal hON e).norm
    rw [norm_zero] at hin
    exact ((hlim.const_mul ‖R t‖).add tendsto_const_nhds).add (hin.mul_const ‖e‖)
  have := ge_of_tendsto hlimR (Eventually.of_forall hkey)
  linarith

end Abstract

/-! ### Part B: explicit Weyl sequences for `−d²/dz² + c` at every `λ ≥ c` -/

theorem st1_bounded : ∃ M, 0 ≤ M ∧ ∀ y, |st1 y| ≤ M := by
  have hcs : HasCompactSupport st1 := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun y hy => ?_
    simp only [mem_Icc, not_and_or, not_le] at hy
    exact st1_eq_zero hy
  obtain ⟨C, hC⟩ := continuous_st1.bounded_above_of_compact_support hcs
  exact ⟨max C 0, le_max_right _ _, fun y => by
    simpa [Real.norm_eq_abs] using (hC y).trans (le_max_left C 0)⟩

theorem st2_bounded : ∃ M, 0 ≤ M ∧ ∀ y, |st2 y| ≤ M := by
  have hcs : HasCompactSupport st2 := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun y hy => ?_
    simp only [mem_Icc, not_and_or, not_le] at hy
    exact st2_eq_zero hy
  obtain ⟨C, hC⟩ := continuous_st2.bounded_above_of_compact_support hcs
  exact ⟨max C 0, le_max_right _ _, fun y => by
    simpa [Real.norm_eq_abs] using (hC y).trans (le_max_left C 0)⟩

theorem abs_st_le (x : ℝ) : |Real.smoothTransition x| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
  exact Real.smoothTransition.le_one x

/-- Plateau bump `η_L(z) = σ(z − L) σ(2L − z)`. -/
def bump (L z : ℝ) : ℝ := Real.smoothTransition (z - L) * Real.smoothTransition (2 * L - z)

/-- `η_L'`. -/
def bump1 (L z : ℝ) : ℝ :=
  st1 (z - L) * Real.smoothTransition (2 * L - z) - Real.smoothTransition (z - L) * st1 (2 * L - z)

/-- `η_L''`. -/
def bump2 (L z : ℝ) : ℝ :=
  st2 (z - L) * Real.smoothTransition (2 * L - z) - 2 * (st1 (z - L) * st1 (2 * L - z)) +
    Real.smoothTransition (z - L) * st2 (2 * L - z)

theorem hasDerivAt_st_sub (L z : ℝ) :
    HasDerivAt (fun z => Real.smoothTransition (z - L)) (st1 (z - L)) z :=
  (hasDerivAt_st (z - L)).comp_sub_const z L

theorem hasDerivAt_st_const_sub (L z : ℝ) :
    HasDerivAt (fun z => Real.smoothTransition (2 * L - z)) (-st1 (2 * L - z)) z :=
  (hasDerivAt_st (2 * L - z)).comp_const_sub (2 * L) z

theorem hasDerivAt_st1_sub (L z : ℝ) :
    HasDerivAt (fun z => st1 (z - L)) (st2 (z - L)) z :=
  (hasDerivAt_st1 (z - L)).comp_sub_const z L

theorem hasDerivAt_st1_const_sub (L z : ℝ) :
    HasDerivAt (fun z => st1 (2 * L - z)) (-st2 (2 * L - z)) z :=
  (hasDerivAt_st1 (2 * L - z)).comp_const_sub (2 * L) z

theorem hasDerivAt_bump (L z : ℝ) : HasDerivAt (bump L) (bump1 L z) z := by
  have h := (hasDerivAt_st_sub L z).mul (hasDerivAt_st_const_sub L z)
  have e : bump L = fun z => Real.smoothTransition (z - L) * Real.smoothTransition (2 * L - z) :=
    rfl
  rw [e]
  convert h using 1
  rw [bump1]
  ring

theorem hasDerivAt_bump1 (L z : ℝ) : HasDerivAt (bump1 L) (bump2 L z) z := by
  have h := ((hasDerivAt_st1_sub L z).mul (hasDerivAt_st_const_sub L z)).sub
    ((hasDerivAt_st_sub L z).mul (hasDerivAt_st1_const_sub L z))
  have e : bump1 L = fun z => st1 (z - L) * Real.smoothTransition (2 * L - z) -
      Real.smoothTransition (z - L) * st1 (2 * L - z) := rfl
  rw [e]
  convert h using 1
  rw [bump2]
  ring

theorem contDiff_bump (L : ℝ) : ContDiff ℝ 2 (bump L) :=
  (st_contDiff2.comp (contDiff_id.sub contDiff_const)).mul
    (st_contDiff2.comp (contDiff_const.sub contDiff_id))

theorem bump_eq_zero_of_le {L z : ℝ} (hz : z ≤ L) : bump L z = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith : z - L ≤ 0), zero_mul]

theorem bump_eq_zero_of_ge {L z : ℝ} (hz : 2 * L ≤ z) : bump L z = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * L - z ≤ 0), mul_zero]

theorem bump_eq_one {L z : ℝ} (h1 : L + 1 ≤ z) (h2 : z ≤ 2 * L - 1) : bump L z = 1 := by
  rw [bump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ z - L),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * L - z), mul_one]

theorem abs_bump1_le {M1 : ℝ} (hM1 : ∀ y, |st1 y| ≤ M1) (L z : ℝ) : |bump1 L z| ≤ 2 * M1 := by
  have h1 := hM1 (z - L)
  have h2 := hM1 (2 * L - z)
  have s1 := abs_st_le (z - L)
  have s2 := abs_st_le (2 * L - z)
  have hM0 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  calc |bump1 L z| ≤ |st1 (z - L)| * |Real.smoothTransition (2 * L - z)| +
        |Real.smoothTransition (z - L)| * |st1 (2 * L - z)| := by
        rw [bump1, ← abs_mul, ← abs_mul]
        exact abs_sub _ _
    _ ≤ M1 * 1 + 1 * M1 := by
        gcongr
    _ = 2 * M1 := by ring

theorem abs_bump2_le {M1 M2 : ℝ} (hM1 : ∀ y, |st1 y| ≤ M1) (hM2 : ∀ y, |st2 y| ≤ M2) (L z : ℝ) :
    |bump2 L z| ≤ 2 * M2 + 2 * M1 ^ 2 := by
  have h1 := hM1 (z - L)
  have h2 := hM1 (2 * L - z)
  have h3 := hM2 (z - L)
  have h4 := hM2 (2 * L - z)
  have s1 := abs_st_le (z - L)
  have s2 := abs_st_le (2 * L - z)
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  calc |bump2 L z| ≤ |st2 (z - L)| * |Real.smoothTransition (2 * L - z)| +
        2 * (|st1 (z - L)| * |st1 (2 * L - z)|) +
        |Real.smoothTransition (z - L)| * |st2 (2 * L - z)| := by
        rw [bump2]
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (le_of_eq ?_))
          (abs_mul _ _).le)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ M2 * 1 + 2 * (M1 * M1) + 1 * M2 := by
        gcongr
    _ = 2 * M2 + 2 * M1 ^ 2 := by ring

/-- `η_L'` and `η_L''` vanish outside `[L, L + 1] ∪ [2L − 1, 2L]`. -/
theorem bump1_bump2_eq_zero {L z : ℝ} (hz : z ∉ Icc L (L + 1) ∪ Icc (2 * L - 1) (2 * L)) :
    bump1 L z = 0 ∧ bump2 L z = 0 := by
  simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hz
  obtain ⟨h1, h2⟩ := hz
  rcases h1 with h1 | h1
  · -- `z < L`
    have e0 : Real.smoothTransition (z - L) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have e1 : st1 (z - L) = 0 := st1_eq_zero (Or.inl (by linarith))
    have e2 : st2 (z - L) = 0 := st2_eq_zero (Or.inl (by linarith))
    simp [bump1, bump2, e0, e1, e2]
  · rcases h2 with h2 | h2
    · -- `L + 1 < z < 2L − 1`
      have e1 : st1 (z - L) = 0 := st1_eq_zero (Or.inr (by linarith))
      have e2 : st2 (z - L) = 0 := st2_eq_zero (Or.inr (by linarith))
      have f1 : st1 (2 * L - z) = 0 := st1_eq_zero (Or.inr (by linarith))
      have f2 : st2 (2 * L - z) = 0 := st2_eq_zero (Or.inr (by linarith))
      simp [bump1, bump2, e1, e2, f1, f2]
    · -- `z > 2L`
      have f0 : Real.smoothTransition (2 * L - z) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have f1 : st1 (2 * L - z) = 0 := st1_eq_zero (Or.inl (by linarith))
      have f2 : st2 (2 * L - z) = 0 := st2_eq_zero (Or.inl (by linarith))
      simp [bump1, bump2, f0, f1, f2]

/-- `φ_c = η_L cos(k·)`. -/
def phiC (L k z : ℝ) : ℝ := bump L z * Real.cos (k * z)

/-- `φ_s = η_L sin(k·)`. -/
def phiS (L k z : ℝ) : ℝ := bump L z * Real.sin (k * z)

def phiC1 (L k z : ℝ) : ℝ := bump1 L z * Real.cos (k * z) - k * (bump L z * Real.sin (k * z))

def phiS1 (L k z : ℝ) : ℝ := bump1 L z * Real.sin (k * z) + k * (bump L z * Real.cos (k * z))

def phiC2 (L k z : ℝ) : ℝ :=
  bump2 L z * Real.cos (k * z) - 2 * k * (bump1 L z * Real.sin (k * z)) -
    k ^ 2 * (bump L z * Real.cos (k * z))

def phiS2 (L k z : ℝ) : ℝ :=
  bump2 L z * Real.sin (k * z) + 2 * k * (bump1 L z * Real.cos (k * z)) -
    k ^ 2 * (bump L z * Real.sin (k * z))

theorem hasDerivAt_kmul (k z : ℝ) : HasDerivAt (fun z => k * z) k z := by
  simpa using (hasDerivAt_id z).const_mul k

theorem hasDerivAt_phiC (L k z : ℝ) : HasDerivAt (phiC L k) (phiC1 L k z) z := by
  have h := (hasDerivAt_bump L z).mul (hasDerivAt_kmul k z).cos
  have e : phiC L k = fun z => bump L z * Real.cos (k * z) := rfl
  rw [e]
  convert h using 1
  rw [phiC1]
  ring

theorem hasDerivAt_phiS (L k z : ℝ) : HasDerivAt (phiS L k) (phiS1 L k z) z := by
  have h := (hasDerivAt_bump L z).mul (hasDerivAt_kmul k z).sin
  have e : phiS L k = fun z => bump L z * Real.sin (k * z) := rfl
  rw [e]
  convert h using 1
  rw [phiS1]
  ring

theorem hasDerivAt_phiC1 (L k z : ℝ) : HasDerivAt (phiC1 L k) (phiC2 L k z) z := by
  have h := ((hasDerivAt_bump1 L z).mul (hasDerivAt_kmul k z).cos).sub
    (((hasDerivAt_bump L z).mul (hasDerivAt_kmul k z).sin).const_mul k)
  have e : phiC1 L k = fun z => bump1 L z * Real.cos (k * z) -
      k * (bump L z * Real.sin (k * z)) := rfl
  rw [e]
  convert h using 1
  rw [phiC2]
  ring

theorem hasDerivAt_phiS1 (L k z : ℝ) : HasDerivAt (phiS1 L k) (phiS2 L k z) z := by
  have h := ((hasDerivAt_bump1 L z).mul (hasDerivAt_kmul k z).sin).add
    (((hasDerivAt_bump L z).mul (hasDerivAt_kmul k z).cos).const_mul k)
  have e : phiS1 L k = fun z => bump1 L z * Real.sin (k * z) +
      k * (bump L z * Real.cos (k * z)) := rfl
  rw [e]
  convert h using 1
  rw [phiS2]
  ring

theorem deriv_phiC (L k : ℝ) : deriv (phiC L k) = phiC1 L k :=
  funext fun z => (hasDerivAt_phiC L k z).deriv

theorem deriv_phiS (L k : ℝ) : deriv (phiS L k) = phiS1 L k :=
  funext fun z => (hasDerivAt_phiS L k z).deriv

theorem deriv2_phiC (L k z : ℝ) : deriv (deriv (phiC L k)) z = phiC2 L k z := by
  rw [deriv_phiC]
  exact (hasDerivAt_phiC1 L k z).deriv

theorem deriv2_phiS (L k z : ℝ) : deriv (deriv (phiS L k)) z = phiS2 L k z := by
  rw [deriv_phiS]
  exact (hasDerivAt_phiS1 L k z).deriv

theorem bump_zero_outside {L z : ℝ} (hz : z ∉ Icc L (2 * L)) : bump L z = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hz
  rcases hz with hz | hz
  · exact bump_eq_zero_of_le hz.le
  · exact bump_eq_zero_of_ge hz.le

theorem isTest_phiC (L k : ℝ) : IsTest (phiC L k) := by
  refine ⟨(contDiff_bump L).mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)), ?_⟩
  refine HasCompactSupport.intro (isCompact_Icc (a := L) (b := 2 * L)) fun z hz => ?_
  rw [phiC, bump_zero_outside hz, zero_mul]

theorem isTest_phiS (L k : ℝ) : IsTest (phiS L k) := by
  refine ⟨(contDiff_bump L).mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)), ?_⟩
  refine HasCompactSupport.intro (isCompact_Icc (a := L) (b := 2 * L)) fun z hz => ?_
  rw [phiS, bump_zero_outside hz, zero_mul]

theorem bump1_zero {L : ℝ} (hL : 0 < L) : bump1 L 0 = 0 := by
  rw [bump1, st1_eq_zero (Or.inl (by linarith : (0 : ℝ) - L < 0)),
    Real.smoothTransition.zero_of_nonpos (by linarith : (0 : ℝ) - L ≤ 0)]
  ring

theorem phiC_zero {L : ℝ} (hL : 0 < L) (k : ℝ) : phiC L k 0 = 0 := by
  rw [phiC, bump_eq_zero_of_le hL.le, zero_mul]

theorem phiS_zero {L : ℝ} (hL : 0 < L) (k : ℝ) : phiS L k 0 = 0 := by
  rw [phiS, bump_eq_zero_of_le hL.le, zero_mul]

theorem deriv_phiC_zero {L : ℝ} (hL : 0 < L) (k : ℝ) : deriv (phiC L k) 0 = 0 := by
  rw [deriv_phiC, phiC1, bump1_zero hL, bump_eq_zero_of_le hL.le]
  ring

theorem deriv_phiS_zero {L : ℝ} (hL : 0 < L) (k : ℝ) : deriv (phiS L k) 0 = 0 := by
  rw [deriv_phiS, phiS1, bump1_zero hL, bump_eq_zero_of_le hL.le]
  ring

/-- `−φ_c'' − k² φ_c = −η_L'' cos(k·) + 2k η_L' sin(k·)`. -/
theorem defect_C (L k z : ℝ) :
    -deriv (deriv (phiC L k)) z - k ^ 2 * phiC L k z =
      -(bump2 L z * Real.cos (k * z)) + 2 * k * (bump1 L z * Real.sin (k * z)) := by
  rw [deriv2_phiC, phiC2, phiC]
  ring

/-- `−φ_s'' − k² φ_s = −η_L'' sin(k·) − 2k η_L' cos(k·)`. -/
theorem defect_S (L k z : ℝ) :
    -deriv (deriv (phiS L k)) z - k ^ 2 * phiS L k z =
      -(bump2 L z * Real.sin (k * z)) - 2 * k * (bump1 L z * Real.cos (k * z)) := by
  rw [deriv2_phiS, phiS2, phiS]
  ring

theorem abs_defect_le {M1 M2 : ℝ} (hM1 : ∀ y, |st1 y| ≤ M1) (hM2 : ∀ y, |st2 y| ≤ M2)
    (L k z : ℝ) (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |-(bump2 L z * x) + 2 * k * (bump1 L z * y)| ≤ (2 * M2 + 2 * M1 ^ 2) + 2 * |k| * (2 * M1) ∧
    |-(bump2 L z * x) - 2 * k * (bump1 L z * y)| ≤ (2 * M2 + 2 * M1 ^ 2) + 2 * |k| * (2 * M1) := by
  have hb1 := abs_bump1_le hM1 L z
  have hb2 := abs_bump2_le hM1 hM2 L z
  have key : |bump2 L z * x| + |2 * k * (bump1 L z * y)| ≤
      (2 * M2 + 2 * M1 ^ 2) + 2 * |k| * (2 * M1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
    have h1 : |bump2 L z| * |x| ≤ (2 * M2 + 2 * M1 ^ 2) * 1 :=
      mul_le_mul hb2 hx (abs_nonneg _) ((abs_nonneg _).trans hb2)
    have h2 : |bump1 L z| * |y| ≤ (2 * M1) * 1 :=
      mul_le_mul hb1 hy (abs_nonneg _) (by linarith)
    nlinarith [abs_nonneg k]
  constructor
  · calc _ ≤ |-(bump2 L z * x)| + |2 * k * (bump1 L z * y)| := abs_add_le _ _
      _ = |bump2 L z * x| + |2 * k * (bump1 L z * y)| := by rw [abs_neg]
      _ ≤ _ := key
  · calc _ ≤ |-(bump2 L z * x)| + |2 * k * (bump1 L z * y)| := abs_sub _ _
      _ = |bump2 L z * x| + |2 * k * (bump1 L z * y)| := by rw [abs_neg]
      _ ≤ _ := key

/-- The complex test vector `w_L = η_L cos(k·) + i η_L sin(k·)` of `L²(0,∞)`. -/
def wvec (L k : ℝ) : L2 :=
  (isTest_phiC L k).memLp.toLp _ + Complex.I • (isTest_phiS L k).memLp.toLp _

theorem wvec_ae (L k : ℝ) :
    (wvec L k : ℝ → ℂ) =ᵐ[μ] fun z => (phiC L k z : ℂ) + (phiS L k z : ℂ) * Complex.I := by
  filter_upwards [Lp.coeFn_add ((isTest_phiC L k).memLp.toLp _)
      (Complex.I • (isTest_phiS L k).memLp.toLp _),
    Lp.coeFn_smul Complex.I ((isTest_phiS L k).memLp.toLp _),
    (isTest_phiC L k).memLp.coeFn_toLp, (isTest_phiS L k).memLp.coeFn_toLp] with z h1 h2 h3 h4
  rw [wvec, h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, mul_comm]

/-- The pointwise modulus: `|w_L(z)| = η_L(z)`. -/
theorem norm_wfun (L k z : ℝ) :
    ‖(phiC L k z : ℂ) + (phiS L k z : ℂ) * Complex.I‖ = bump L z := by
  rw [Complex.norm_add_mul_I, phiC, phiS]
  have hb : 0 ≤ bump L z :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h : (bump L z * Real.cos (k * z)) ^ 2 + (bump L z * Real.sin (k * z)) ^ 2 = bump L z ^ 2 := by
    have := Real.cos_sq_add_sin_sq (k * z)
    linear_combination bump L z ^ 2 * this
  rw [h, Real.sqrt_sq hb]

/-- `T` acts as `−d²/dz² + c` on the real test functions vanishing to first order at `0`. -/
def ActsOnTests (T : L2 →ₗ.[ℂ] L2) (c : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ∀ hφ : IsTest φ, φ 0 = 0 → deriv φ 0 = 0 →
    ∃ h : hφ.memLp.toLp _ ∈ T.domain,
      (T ⟨hφ.memLp.toLp _, h⟩ : ℝ → ℂ) =ᵐ[μ] fun z => ((-deriv (deriv φ) z + c * φ z : ℝ) : ℂ)

theorem mu_Icc_ne_top (x y : ℝ) : μ (Icc x y) ≠ ∞ :=
  ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top).ne

theorem mu_real_Icc {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : μ.real (Icc x y) = y - x := by
  rw [measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (fun z hz => mem_Ioi.mpr (lt_of_lt_of_le hx hz.1)),
    Real.volume_real_Icc_of_le hxy]

/-- The set `S_L = [L, L + 1] ∪ [2L − 1, 2L]` carrying `η_L'`, `η_L''`. -/
def edgeSet (L : ℝ) : Set ℝ := Icc L (L + 1) ∪ Icc (2 * L - 1) (2 * L)

theorem measurableSet_edgeSet (L : ℝ) : MeasurableSet (edgeSet L) :=
  measurableSet_Icc.union measurableSet_Icc

theorem mu_edgeSet_ne_top (L : ℝ) : μ (edgeSet L) ≠ ∞ :=
  (measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨(mu_Icc_ne_top _ _).lt_top, (mu_Icc_ne_top _ _).lt_top⟩) |>.ne

theorem mu_real_edgeSet_le {L : ℝ} (hL : 1 < L) : μ.real (edgeSet L) ≤ 2 := by
  have h1 := mu_real_Icc (x := L) (y := L + 1) (by linarith) (by linarith)
  have h2 := mu_real_Icc (x := 2 * L - 1) (y := 2 * L) (by linarith) (by linarith)
  calc μ.real (edgeSet L) ≤ μ.real (Icc L (L + 1)) + μ.real (Icc (2 * L - 1) (2 * L)) :=
        measureReal_union_le _ _
    _ = 2 := by rw [h1, h2]; ring

/-- **Lower bound** `‖w_L‖ ≥ √(L − 2)` for `L ≥ 2`. -/
theorem sqrt_le_norm_wvec {L : ℝ} (hL : 2 ≤ L) (k : ℝ) : Real.sqrt (L - 2) ≤ ‖wvec L k‖ := by
  have hS : MeasurableSet (Icc (L + 1) (2 * L - 1)) := measurableSet_Icc
  set g : L2 := indicatorConstLp 2 hS (mu_Icc_ne_top _ _) (1 : ℂ) with hg
  have hgn : ‖g‖ = Real.sqrt (L - 2) := by
    rw [hg, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      mu_real_Icc (by linarith) (by linarith), Real.sqrt_eq_rpow]
    congr 1
    ring
  rw [← hgn]
  have h := Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (f := g) (g := wvec L k) ?_
  · simpa using h
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := mu_Icc_ne_top _ _)
      (c := (1 : ℂ)), wvec_ae L k] with z h1 h2
  rw [h1, h2, one_mul, norm_wfun]
  by_cases hz : z ∈ Icc (L + 1) (2 * L - 1)
  · rw [indicator_of_mem hz, norm_one, bump_eq_one hz.1 hz.2]
  · rw [indicator_of_notMem hz, norm_zero]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The constant `B_k = 2M₂ + 2M₁² + 4|k| M₁` bounding `|η_L''| + 2|k| |η_L'|`. -/
def bconst (M1 M2 k : ℝ) : ℝ := (2 * M2 + 2 * M1 ^ 2) + 2 * |k| * (2 * M1)

/-- Pointwise defect bound: `|D_L(z)| ≤ 2 B_k 1_{S_L}(z)`. -/
theorem norm_defect_le {M1 M2 : ℝ} (hM1 : ∀ y, |st1 y| ≤ M1) (hM2 : ∀ y, |st2 y| ≤ M2)
    (L k z : ℝ) :
    ‖((-deriv (deriv (phiC L k)) z - k ^ 2 * phiC L k z : ℝ) : ℂ) +
        ((-deriv (deriv (phiS L k)) z - k ^ 2 * phiS L k z : ℝ) : ℂ) * Complex.I‖ ≤
      2 * bconst M1 M2 k * ‖(edgeSet L).indicator (fun _ => (1 : ℂ)) z‖ := by
  rw [defect_C, defect_S]
  by_cases hz : z ∈ edgeSet L
  · rw [indicator_of_mem hz, norm_one, mul_one]
    obtain ⟨h1, -⟩ := abs_defect_le hM1 hM2 L k z (Real.cos (k * z)) (Real.sin (k * z))
      (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    obtain ⟨-, h3⟩ := abs_defect_le hM1 hM2 L k z (Real.sin (k * z)) (Real.cos (k * z))
      (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    have hn := Complex.norm_le_abs_re_add_abs_im
      (((-(bump2 L z * Real.cos (k * z)) + 2 * k * (bump1 L z * Real.sin (k * z)) : ℝ) : ℂ) +
        ((-(bump2 L z * Real.sin (k * z)) - 2 * k * (bump1 L z * Real.cos (k * z)) : ℝ) : ℂ) *
          Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add] at hn
    rw [bconst]
    linarith
  · rw [indicator_of_notMem hz, norm_zero, mul_zero]
    obtain ⟨e1, e2⟩ := bump1_bump2_eq_zero hz
    simp [e1, e2]

/-- **Upper bound of the defect.**  If `T` acts as `−d²/dz² + c` on the tests vanishing to first
order at `0`, then for `L ≥ 2` the vector `w_L` lies in `dom T` and
`‖T w_L − (c + k²) w_L‖ ≤ 2 B_k √2`. -/
theorem wvec_mem_and_defect_le {T : L2 →ₗ.[ℂ] L2} {c : ℝ} (hT : ActsOnTests T c)
    {M1 M2 : ℝ} (hM1 : ∀ y, |st1 y| ≤ M1) (hM2 : ∀ y, |st2 y| ≤ M2) {L : ℝ} (hL : 2 ≤ L) (k : ℝ) :
    ∃ h : wvec L k ∈ T.domain,
      ‖T ⟨wvec L k, h⟩ - ((c + k ^ 2 : ℝ) : ℂ) • wvec L k‖ ≤
        2 * bconst M1 M2 k * Real.sqrt 2 := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hc, hcae⟩ := hT _ (isTest_phiC L k) (phiC_zero hL0 k) (deriv_phiC_zero hL0 k)
  obtain ⟨hs, hsae⟩ := hT _ (isTest_phiS L k) (phiS_zero hL0 k) (deriv_phiS_zero hL0 k)
  have hw : wvec L k ∈ T.domain := T.domain.add_mem hc (T.domain.smul_mem Complex.I hs)
  refine ⟨hw, ?_⟩
  have hsplit : (⟨wvec L k, hw⟩ : T.domain) = ⟨_, hc⟩ + Complex.I • ⟨_, hs⟩ := rfl
  have hTw : T ⟨wvec L k, hw⟩ = T ⟨_, hc⟩ + Complex.I • T ⟨_, hs⟩ := by
    rw [hsplit, T.map_add, T.map_smul]
  have hS := measurableSet_edgeSet L
  set g : L2 := indicatorConstLp 2 hS (mu_edgeSet_ne_top L) (1 : ℂ) with hg
  have hgn : ‖g‖ ≤ Real.sqrt 2 := by
    rw [hg, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    have h2 : (1 / ENNReal.toReal (2 : ℝ≥0∞)) = (1 / (2 : ℝ)) := by norm_num
    rw [h2, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (mu_real_edgeSet_le (by linarith))
  have hB : 0 ≤ bconst M1 M2 k := by
    have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
    have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
    unfold bconst
    positivity
  have hD := Lp.norm_le_mul_norm_of_ae_le_mul (c := 2 * bconst M1 M2 k)
    (f := T ⟨wvec L k, hw⟩ - ((c + k ^ 2 : ℝ) : ℂ) • wvec L k) (g := g) ?_
  · calc _ ≤ 2 * bconst M1 M2 k * ‖g‖ := hD
      _ ≤ 2 * bconst M1 M2 k * Real.sqrt 2 := by gcongr
  rw [hTw]
  filter_upwards [Lp.coeFn_sub (T ⟨_, hc⟩ + Complex.I • T ⟨_, hs⟩)
      (((c + k ^ 2 : ℝ) : ℂ) • wvec L k),
    Lp.coeFn_add (T ⟨_, hc⟩) (Complex.I • T ⟨_, hs⟩),
    Lp.coeFn_smul Complex.I (T ⟨_, hs⟩), Lp.coeFn_smul (((c + k ^ 2 : ℝ) : ℂ)) (wvec L k),
    hcae, hsae, wvec_ae L k,
    indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := mu_edgeSet_ne_top L) (c := (1 : ℂ))]
    with z h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.smul_apply, h5, h6, h7, h8,
    smul_eq_mul, smul_eq_mul]
  have e : ((-deriv (deriv (phiC L k)) z + c * phiC L k z : ℝ) : ℂ) +
      Complex.I * ((-deriv (deriv (phiS L k)) z + c * phiS L k z : ℝ) : ℂ) -
      ((c + k ^ 2 : ℝ) : ℂ) * ((phiC L k z : ℂ) + (phiS L k z : ℂ) * Complex.I) =
      ((-deriv (deriv (phiC L k)) z - k ^ 2 * phiC L k z : ℝ) : ℂ) +
        ((-deriv (deriv (phiS L k)) z - k ^ 2 * phiS L k z : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e]
  exact norm_defect_le hM1 hM2 L k z

/-- The scales `L_n = 3 · 2ⁿ`. -/
def scale (n : ℕ) : ℝ := 3 * 2 ^ n

theorem three_le_scale (n : ℕ) : 3 ≤ scale n := by
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  unfold scale
  linarith

theorem two_mul_scale_le {m n : ℕ} (h : m < n) : 2 * scale m ≤ scale n := by
  have h1 : (2 : ℝ) ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at h1
  unfold scale
  linarith

/-- The supports of `η_{L_m}` and `η_{L_n}` meet at most where both vanish. -/
theorem bump_scale_eq_zero {m n : ℕ} (h : m ≠ n) (z : ℝ) :
    bump (scale m) z = 0 ∨ bump (scale n) z = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · by_cases hz : z ≤ scale n
    · exact Or.inr (bump_eq_zero_of_le hz)
    · exact Or.inl (bump_eq_zero_of_ge ((two_mul_scale_le h).trans (not_le.mp hz).le))
  · by_cases hz : z ≤ scale m
    · exact Or.inl (bump_eq_zero_of_le hz)
    · exact Or.inr (bump_eq_zero_of_ge ((two_mul_scale_le h).trans (not_le.mp hz).le))

/-- `⟪w_{L_m}, w_{L_n}⟫ = 0` for `m ≠ n`. -/
theorem inner_wvec_scale {m n : ℕ} (h : m ≠ n) (k : ℝ) :
    ⟪wvec (scale m) k, wvec (scale n) k⟫ = 0 := by
  rw [L2.inner_def]
  have hz : (fun z => ⟪(wvec (scale m) k : ℝ → ℂ) z, (wvec (scale n) k : ℝ → ℂ) z⟫) =ᵐ[μ]
      fun _ => (0 : ℂ) := by
    filter_upwards [wvec_ae (scale m) k, wvec_ae (scale n) k] with z h1 h2
    rw [h1, h2]
    rcases bump_scale_eq_zero h z with h0 | h0
    · simp [phiC, phiS, h0]
    · simp [phiC, phiS, h0]
  rw [integral_congr_ae hz, integral_zero]

theorem norm_wvec_scale_pos (n : ℕ) (k : ℝ) : 0 < ‖wvec (scale n) k‖ := by
  have h := sqrt_le_norm_wvec (by linarith [three_le_scale n]) k (L := scale n)
  have h0 : 0 < Real.sqrt (scale n - 2) := Real.sqrt_pos.mpr (by linarith [three_le_scale n])
  linarith

theorem tendsto_inv_sqrt_scale :
    Tendsto (fun n : ℕ => (Real.sqrt (scale n - 2))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h2 : Tendsto (fun n : ℕ => scale n - 2) atTop atTop := by
    have h3 := tendsto_atTop_add_const_right _ (-2) (h1.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    refine h3.congr fun n => ?_
    simp [scale, sub_eq_add_neg]
  exact (Real.tendsto_sqrt_atTop.comp h2).inv_tendsto_atTop

/-- **Explicit Weyl sequences.**  If `T` acts as `−d²/dz² + c` on the real test functions vanishing
to first order at `0`, then every real `λ ≥ c` lies in the Weyl spectrum of `T`: with
`k = √(λ − c)`, the vectors `w_{L_n}/‖w_{L_n}‖` are orthonormal, lie in `dom T`, and
`‖(T − λ) w_{L_n}/‖w_{L_n}‖‖ ≤ 2√2 B_k / √(L_n − 2) → 0`. -/
theorem mem_weylSpectrum_of_actsOnTests {T : L2 →ₗ.[ℂ] L2} {c : ℝ} (hT : ActsOnTests T c)
    {lam : ℝ} (hlam : c ≤ lam) : (lam : ℂ) ∈ weylSpectrum T := by
  obtain ⟨M1, -, hM1⟩ := st1_bounded
  obtain ⟨M2, -, hM2⟩ := st2_bounded
  set k : ℝ := Real.sqrt (lam - c) with hk
  have hk2 : ((c + k ^ 2 : ℝ) : ℂ) = (lam : ℂ) := by
    rw [hk, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  have hmem : ∀ n : ℕ, ∃ h : wvec (scale n) k ∈ T.domain,
      ‖T ⟨wvec (scale n) k, h⟩ - ((c + k ^ 2 : ℝ) : ℂ) • wvec (scale n) k‖ ≤
        2 * bconst M1 M2 k * Real.sqrt 2 :=
    fun n => wvec_mem_and_defect_le hT hM1 hM2 (by linarith [three_le_scale n]) k
  let u : ℕ → T.domain := fun n =>
    (((‖wvec (scale n) k‖⁻¹ : ℝ)) : ℂ) • ⟨wvec (scale n) k, (hmem n).fst⟩
  have hu : ∀ n, (u n : L2) = (((‖wvec (scale n) k‖⁻¹ : ℝ)) : ℂ) • wvec (scale n) k :=
    fun n => rfl
  refine ⟨u, ⟨⟨fun n => ?_, fun i j hij => ?_⟩, ?_⟩⟩
  · show ‖(u n : L2)‖ = 1
    rw [hu, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_wvec_scale_pos n k).ne']
  · show ⟪(u i : L2), (u j : L2)⟫ = 0
    rw [hu, hu, inner_smul_left, inner_smul_right, inner_wvec_scale hij k, mul_zero, mul_zero]
  · have hbound : ∀ n, ‖T (u n) - (lam : ℂ) • (u n : L2)‖ ≤
        (2 * bconst M1 M2 k * Real.sqrt 2) * (Real.sqrt (scale n - 2))⁻¹ := by
      intro n
      have e1 : T (u n) = (((‖wvec (scale n) k‖⁻¹ : ℝ)) : ℂ) •
          T ⟨wvec (scale n) k, (hmem n).fst⟩ := T.map_smul _ _
      have e2 : T (u n) - (lam : ℂ) • (u n : L2) = (((‖wvec (scale n) k‖⁻¹ : ℝ)) : ℂ) •
          (T ⟨wvec (scale n) k, (hmem n).fst⟩ - ((c + k ^ 2 : ℝ) : ℂ) • wvec (scale n) k) := by
        rw [e1, hu, smul_sub, smul_comm (lam : ℂ), ← hk2]
      rw [e2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, mul_comm]
      have hpos := norm_wvec_scale_pos n k
      have hlow := sqrt_le_norm_wvec (by linarith [three_le_scale n]) k (L := scale n)
      have h0 : 0 < Real.sqrt (scale n - 2) := Real.sqrt_pos.mpr (by linarith [three_le_scale n])
      have hB : 0 ≤ 2 * bconst M1 M2 k * Real.sqrt 2 :=
        (norm_nonneg _).trans (hmem n).snd
      calc ‖T ⟨wvec (scale n) k, (hmem n).fst⟩ - ((c + k ^ 2 : ℝ) : ℂ) • wvec (scale n) k‖ *
            ‖wvec (scale n) k‖⁻¹
          ≤ (2 * bconst M1 M2 k * Real.sqrt 2) * ‖wvec (scale n) k‖⁻¹ := by
            gcongr
            exact (hmem n).snd
        _ ≤ (2 * bconst M1 M2 k * Real.sqrt 2) * (Real.sqrt (scale n - 2))⁻¹ := by
            gcongr
    have hlim : Tendsto (fun n : ℕ => (2 * bconst M1 M2 k * Real.sqrt 2) *
        (Real.sqrt (scale n - 2))⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_sqrt_scale.const_mul (2 * bconst M1 M2 k * Real.sqrt 2)
    exact squeeze_zero (fun n => norm_nonneg _) hbound hlim

/-! ### Part C: the Weyl spectra of `H_D` and `H_R`; manuscript form -/

variable {β : ℝ}

/-- `H_D` acts as `−d²/dz² + c` on the test functions vanishing to first order at `0` (#611). -/
theorem HD_actsOnTests {c t : ℝ} (ht : t < c - β ^ 2) (ha : 0 < aOf c t) :
    ActsOnTests (HD ha t) c :=
  fun _ hφ h0 _ => HD_core ht ha hφ h0

/-- `H_R` acts as `−d²/dz² + c` on the test functions vanishing to first order at `0` (#611). -/
theorem HR_actsOnTests {c t : ℝ} (ht : t < c - β ^ 2) (ha : 0 < aOf c t) (hab : β < aOf c t) :
    ActsOnTests (HR ha β t) c :=
  fun _ hφ h0 h1 => HR_core ht ha hab hφ (by rw [h1, h0, mul_zero])

/-- **Proposition 14.2: Weyl spectrum and real resolvent set of `H_D` and `H_R`.**
With `c = ‖κ‖²`, `κ ∈ ℝ²`, `β > 0`, `t₀ = c − β²`, a fixed level `t₁ < t₀`, `a₁ = √(c − t₁)` and the
self-adjoint operators `H_D = t₁ + K_D(a₁)⁻¹`, `H_R = t₁ + K_R(a₁)⁻¹` of #611 (#632, #715, #756):

1. `weylSpectrum H_D = [c, ∞)` and `weylSpectrum H_R = [c, ∞)` as subsets of `ℂ`
   (the rank-one perturbation of the resolvent preserves the Weyl spectrum; the eigenvalue `t₀`
   of `H_R` is not in it);
2. for real `λ`: `H_D − λ` has a bounded left inverse on `dom H_D` iff `λ < c`;
3. for real `λ`: `H_R − λ` has a bounded left inverse on `dom H_R` iff `λ < c` and `λ ≠ t₀`. -/
theorem prop14_2_essential_spectrum {κ : EuclideanSpace ℝ (Fin 2)} (hβ : 0 < β) {t₁ : ℝ}
    (ht₁ : t₁ < ‖κ‖ ^ 2 - β ^ 2) :
    weylSpectrum (HD (aOf_pos hβ ht₁) t₁) = Complex.ofReal '' Ici (‖κ‖ ^ 2) ∧
    weylSpectrum (HR (aOf_pos hβ ht₁) β t₁) = Complex.ofReal '' Ici (‖κ‖ ^ 2) ∧
    (∀ lam : ℝ, (∃ S : L2 →L[ℂ] L2, ∀ u : (HD (aOf_pos hβ ht₁) t₁).domain,
        S (HD (aOf_pos hβ ht₁) t₁ u - (lam : ℂ) • (u : L2)) = u) ↔ lam < ‖κ‖ ^ 2) ∧
    (∀ lam : ℝ, (∃ S : L2 →L[ℂ] L2, ∀ u : (HR (aOf_pos hβ ht₁) β t₁).domain,
        S (HR (aOf_pos hβ ht₁) β t₁ u - (lam : ℂ) • (u : L2)) = u) ↔
        lam < ‖κ‖ ^ 2 ∧ lam ≠ ‖κ‖ ^ 2 - β ^ 2) := by
  have ha₁ := aOf_pos hβ ht₁
  have hab₁ := lt_aOf hβ ht₁
  obtain ⟨hRsa, hDsa, hR1, hR2, hD3, -, hC⟩ := prop14_2_simple_pole (κ := κ) hβ ht₁
  have hDsym := inner_map_symm_of_isSelfAdjoint hDsa
  have hRsym := inner_map_symm_of_isSelfAdjoint hRsa
  have hDweyl : ∀ lam : ℝ, ‖κ‖ ^ 2 ≤ lam → (lam : ℂ) ∈ weylSpectrum (HD ha₁ t₁) :=
    fun lam h => mem_weylSpectrum_of_actsOnTests (HD_actsOnTests ht₁ ha₁) h
  have hRweyl : ∀ lam : ℝ, ‖κ‖ ^ 2 ≤ lam → (lam : ℂ) ∈ weylSpectrum (HR ha₁ β t₁) :=
    fun lam h => mem_weylSpectrum_of_actsOnTests (HR_actsOnTests ht₁ ha₁ hab₁) h
  have hDinv : ∀ lam : ℝ, lam < ‖κ‖ ^ 2 → ∃ S : L2 →L[ℂ] L2, ∀ u : (HD ha₁ t₁).domain,
      S (HD ha₁ t₁ u - (lam : ℂ) • (u : L2)) = u :=
    fun lam h => ⟨_, (hD3 lam h).2.2⟩
  have hRinv : ∀ lam : ℝ, lam < ‖κ‖ ^ 2 → lam ≠ ‖κ‖ ^ 2 - β ^ 2 →
      ∃ S : L2 →L[ℂ] L2, ∀ u : (HR ha₁ β t₁).domain,
        S (HR ha₁ β t₁ u - (lam : ℂ) • (u : L2)) = u :=
    fun lam h hne => ⟨_, (hR1 lam h hne).2.2.2.2.1⟩
  have ht₀c : ‖κ‖ ^ 2 - β ^ 2 < ‖κ‖ ^ 2 := by
    have := sq_pos_of_pos hβ
    linarith
  -- the eigenvalue `t₀` of `H_R` is not in the Weyl spectrum
  have hpole : ((‖κ‖ ^ 2 - β ^ 2 : ℝ) : ℂ) ∉ weylSpectrum (HR ha₁ β t₁) := by
    refine not_mem_weylSpectrum_of_simple_pole (R := fun t => KRopT (aOf (‖κ‖ ^ 2) t) β)
      (Q := eigProj β) (e := eigVec β) (fun x => rfl) ?_ hC
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_c hβ (‖κ‖ ^ 2)), self_mem_nhdsWithin]
      with t h1 h2
    have htc : t < ‖κ‖ ^ 2 := by nlinarith [sq_nonneg β]
    exact (hR1 t htc h2).2.2.2.2.1
  -- the Weyl spectra
  have hreal : ∀ {T : L2 →ₗ.[ℂ] L2}, (∀ x y : T.domain, ⟪T x, (y : L2)⟫ = ⟪(x : L2), T y⟫) →
      ∀ lam : ℂ, lam ∈ weylSpectrum T → lam = ((lam.re : ℝ) : ℂ) := by
    intro T hsym lam hl
    by_cases him : lam.im = 0
    · exact Complex.ext (by simp) (by simp [him])
    · exact absurd hl (not_mem_weylSpectrum_of_im_ne_zero hsym him)
  refine ⟨?_, ?_, fun lam => ?_, fun lam => ?_⟩
  · ext lam
    constructor
    · intro hl
      have hre := hreal hDsym lam hl
      refine ⟨lam.re, ?_, hre.symm⟩
      rw [mem_Ici]
      by_contra hlt
      obtain ⟨S, hS⟩ := hDinv lam.re (not_le.mp hlt)
      rw [hre] at hl
      exact not_mem_weylSpectrum_of_leftInverse S hS hl
    · rintro ⟨x, hx, rfl⟩
      exact hDweyl x hx
  · ext lam
    constructor
    · intro hl
      have hre := hreal hRsym lam hl
      refine ⟨lam.re, ?_, hre.symm⟩
      rw [mem_Ici]
      by_contra hlt
      rw [hre] at hl
      by_cases hne : lam.re = ‖κ‖ ^ 2 - β ^ 2
      · rw [hne] at hl
        exact hpole hl
      · obtain ⟨S, hS⟩ := hRinv lam.re (not_le.mp hlt) hne
        exact not_mem_weylSpectrum_of_leftInverse S hS hl
    · rintro ⟨x, hx, rfl⟩
      exact hRweyl x hx
  · constructor
    · rintro ⟨S, hS⟩
      by_contra hge
      exact not_mem_weylSpectrum_of_leftInverse S hS (hDweyl lam (not_lt.mp hge))
    · exact hDinv lam
  · constructor
    · rintro ⟨S, hS⟩
      refine ⟨?_, ?_⟩
      · by_contra hge
        exact not_mem_weylSpectrum_of_leftInverse S hS (hRweyl lam (not_lt.mp hge))
      · rintro rfl
        obtain ⟨u, hu0, hu⟩ := (hR2 (‖κ‖ ^ 2 - β ^ 2) ht₀c).mpr rfl
        apply hu0
        have h := hS u
        rw [hu, sub_self, map_zero] at h
        exact h.symm
    · rintro ⟨h1, h2⟩
      exact hRinv lam h1 h2

end

end Manuscript16.RobinDirichletEssentialSpectrum

#print axioms Manuscript16.RobinDirichletEssentialSpectrum.IsWeylSeq
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.weylSpectrum
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.not_mem_weylSpectrum_of_leftInverse
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.inner_map_symm_of_isSelfAdjoint
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.abs_im_mul_norm_sq_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.not_mem_weylSpectrum_of_im_ne_zero
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.tendsto_inner_of_orthonormal
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.not_mem_weylSpectrum_of_simple_pole
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.st1_bounded
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.st2_bounded
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.abs_st_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump1
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump2
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_st_sub
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_st_const_sub
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_st1_sub
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_st1_const_sub
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_bump
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_bump1
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.contDiff_bump
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump_eq_zero_of_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump_eq_zero_of_ge
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump_eq_one
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.abs_bump1_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.abs_bump2_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump1_bump2_eq_zero
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.phiC
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.phiS
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.phiC1
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.phiS1
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.phiC2
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.phiS2
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_kmul
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_phiC
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_phiS
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_phiC1
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.hasDerivAt_phiS1
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.deriv_phiC
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.deriv_phiS
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.deriv2_phiC
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.deriv2_phiS
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump_zero_outside
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.isTest_phiC
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.isTest_phiS
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump1_zero
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.phiC_zero
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.phiS_zero
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.deriv_phiC_zero
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.deriv_phiS_zero
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.defect_C
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.defect_S
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.abs_defect_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.wvec
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.wvec_ae
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.norm_wfun
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.ActsOnTests
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.mu_Icc_ne_top
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.mu_real_Icc
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.edgeSet
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.measurableSet_edgeSet
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.mu_edgeSet_ne_top
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.mu_real_edgeSet_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.sqrt_le_norm_wvec
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bconst
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.norm_defect_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.wvec_mem_and_defect_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.scale
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.three_le_scale
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.two_mul_scale_le
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.bump_scale_eq_zero
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.inner_wvec_scale
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.norm_wvec_scale_pos
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.tendsto_inv_sqrt_scale
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.mem_weylSpectrum_of_actsOnTests
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.HD_actsOnTests
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.HR_actsOnTests
#print axioms Manuscript16.RobinDirichletEssentialSpectrum.prop14_2_essential_spectrum
