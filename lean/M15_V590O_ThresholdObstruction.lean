import M15_V590O_EulerianLogLower

/-! A nonlinear logarithmic lower bound, conditional only on the positive
inverse-fourth tail estimate. This concerns the Jost normalization, not
the quotient defining the Green kernel. -/
noncomputable section
open Complex
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm M15.Jost522.Fredholm.Parametric

def centerLaplace (g : M15.Normalized.Generator) (s : ℝ) (hs : 0 ≤ s) : ℝ :=
  (sol 0 g.scatteringProfile 0 0 (imaginaryWave s) (imaginaryWave_nonneg hs) 0).re

def centerSecond (g : M15.Normalized.Generator) (s : ℝ) (hs : 0 ≤ s) : ℝ :=
  centerLaplace g 0 (by simp)-2*centerLaplace g s hs+centerLaplace g (2*s) (by positivity)

theorem eulerian_full_second_difference (g : M15.Normalized.Generator)
    (htail : ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 ≤ y → c/(1+y)^4 ≤ g.v y) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, ∀ hs : 0 < s, s ≤ 1/2 →
      C*s^2*Real.log (1/(2*s)) ≤ centerSecond g s hs.le := by
  obtain ⟨C,hC,h⟩ := Eulerian_second_density_lower g htail
  refine ⟨C,hC,fun s hs hs1 => ?_⟩
  apply (h s hs hs1).trans
  rw [← secondDensity_integral _ hs.le]
  exact full_second_difference_ge_first 0 _ hs.le 0

theorem eulerian_no_quadratic_bound (g : M15.Normalized.Generator)
    (htail : ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 ≤ y → c/(1+y)^4 ≤ g.v y) :
    ¬ ∃ M δ : ℝ, 0 < δ ∧ ∀ s : ℝ, ∀ hs : 0 < s, s < δ →
      centerSecond g s hs.le ≤ M*s^2 := by
  obtain ⟨C,hC,h⟩ := eulerian_full_second_difference g htail
  rintro ⟨M,δ,hδ,hbound⟩
  let s := min (δ/2) (1/(4*Real.exp (max (M/C) 0)))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
  have hexp : 1 ≤ Real.exp (max (M/C) 0) := Real.one_le_exp (le_max_right _ _)
  have hs1 : s ≤ 1/2 := by
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity : 0 < 4*Real.exp (max (M/C) 0))).2
    linarith
  have hlog : M/C < Real.log (1/(2*s)) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).2
    apply (Real.exp_le_exp.mpr (le_max_left _ _)).trans_lt
    apply (lt_div_iff₀ (by positivity : 0 < 2*s)).2
    have hle := min_le_right (δ/2) (1/(4*Real.exp (max (M/C) 0)))
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4*Real.exp (max (M/C) 0) by positivity)
    rw [mul_one_div_cancel (by positivity : 4*Real.exp (max (M/C) 0) ≠ 0)] at hmul
    change 4*Real.exp (max (M/C) 0)*s ≤ 1 at hmul
    nlinarith
  have hh := mul_lt_mul_of_pos_left hlog (show 0 < C*s^2 by positivity)
  have he : C*s^2*(M/C)=M*s^2 := by field_simp; ring
  rw [he] at hh
  exact (not_lt_of_ge ((h s hs hs1).trans (hbound s hs hsδ))) hh

end M15.Threshold
