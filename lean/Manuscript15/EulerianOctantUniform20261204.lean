import Manuscript15.EulerianOctant20261203

noncomputable section
namespace Manuscript15.EulerianOctantUniform20261204
open Manuscript15.EulerianOctant20261203

def multiplier (h t : ℝ) : ℝ := 2 * Real.sin (h*t/2) / h

theorem multiplier_abs_le (h t : ℝ) (hh : 0 < h) :
    |multiplier h t| ≤ |t| := by
  unfold multiplier
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos hh]
  apply (div_le_iff₀ hh).2
  have hs := Real.abs_sin_le_abs (x := h*t/2)
  rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  nlinarith only [hs]

theorem multiplier_error (h t : ℝ) (hh : 0 < h) :
    |multiplier h t-t| ≤ h^2*|t|^3/24 := by
  have he : multiplier h t-t = 2*(Real.sin (h*t/2)-h*t/2)/h := by
    unfold multiplier
    field_simp [hh.ne'] <;> ring
  rw [he,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hh]
  apply (div_le_iff₀ hh).2
  have hs := Real.abs_sub_sin_le (h*t/2)
  rw [abs_sub_comm, abs_div,abs_mul,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have heq : (h*|t|/2)^3/6 = h^3*|t|^3/48 := by ring
  rw [heq] at hs
  linarith only [hs,show h^2*|t|^3/24*h=h^3*|t|^3/24 by ring]

theorem agnesi_difference_bound (x y : ℝ) :
    |agnesi x-agnesi y| ≤ |x-y| * (|x|+|y|) := by
  have hx : 0 < 1+x^2 := by positivity
  have hy : 0 < 1+y^2 := by positivity
  have hd : 0 < (1+x^2)*(1+y^2) := mul_pos hx hy
  have he : agnesi x-agnesi y = (y-x)*(y+x)/((1+x^2)*(1+y^2)) := by
    unfold agnesi
    field_simp [hx.ne',hy.ne'] <;> ring
  rw [he,abs_div,abs_of_pos hd,abs_mul,abs_sub_comm]
  apply (div_le_iff₀ hd).2
  have h1 : |x+y| ≤ |x|+|y| := abs_add_le _ _
  have h2 : 1 ≤ (1+x^2)*(1+y^2) := by
    nlinarith only [sq_nonneg x,sq_nonneg y,mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  calc
    |x-y| * |y+x| ≤ |x-y| * (|x|+|y|) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [add_comm y x] using h1
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h2
        (mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))

theorem resolvent_error (h t : ℝ) (hh : 0 < h) :
    |discreteSymbol h t-agnesi t| ≤ h^2*|t|^4/12 := by
  rw [discrete_symbol_agnesi]
  change |agnesi (multiplier h t)-agnesi t| ≤ _
  calc
    _ ≤ |multiplier h t-t| * (|multiplier h t|+|t|) :=
      agnesi_difference_bound _ _
    _ ≤ (h^2*|t|^3/24)*(|t|+|t|) :=
      mul_le_mul (multiplier_error h t hh)
        (add_le_add (multiplier_abs_le h t hh) (le_refl |t|))
        (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    _ = _ := by ring

theorem resolvent_uniform_bound (h M t : ℝ) (hh : 0 < h) (hM : |t| ≤ M) :
    |discreteSymbol h t-agnesi t| ≤ h^2*M^4/12 := by
  apply (resolvent_error h t hh).trans
  have hm : 0 ≤ M := (abs_nonneg t).trans hM
  gcongr

/-- Uniform convergence on every bounded frequency set as h tends to zero
through positive values; quantitative epsilon-delta formulation. -/
theorem resolvent_uniform (M eps : ℝ) (hM : 0 ≤ M) (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ h : ℝ, 0 < h → h < delta →
      ∀ t : ℝ, |t| ≤ M → |discreteSymbol h t-agnesi t| < eps := by
  let C : ℝ := M^4/12+1
  have hC : 0 < C := by dsimp [C]; positivity
  let delta := Real.sqrt (eps/C)
  have hd : 0 < delta := Real.sqrt_pos.2 (div_pos heps hC)
  refine ⟨delta,hd,?_⟩
  intro h hh hlt t ht
  have hs : delta^2 = eps/C := Real.sq_sqrt (div_nonneg heps.le hC.le)
  have hsq : h^2 < delta^2 := by nlinarith only [mul_pos (sub_pos.mpr hlt) (show 0 < delta+h by linarith)]
  have hmul : h^2*C < eps := by
    apply (lt_div_iff₀ hC).1
    simpa only [hs] using hsq
  apply (resolvent_uniform_bound h M t hh ht).trans_lt
  have hle : h^2*M^4/12 ≤ h^2*C := by
    dsimp [C]
    nlinarith only [sq_nonneg h, show h^2*(M^4/12+1)=h^2*M^4/12+h^2 by ring]
  exact hle.trans_lt hmul

end Manuscript15.EulerianOctantUniform20261204

#print axioms Manuscript15.EulerianOctantUniform20261204.multiplier_abs_le
#print axioms Manuscript15.EulerianOctantUniform20261204.multiplier_error
#print axioms Manuscript15.EulerianOctantUniform20261204.agnesi_difference_bound
#print axioms Manuscript15.EulerianOctantUniform20261204.resolvent_error
#print axioms Manuscript15.EulerianOctantUniform20261204.resolvent_uniform_bound
#print axioms Manuscript15.EulerianOctantUniform20261204.resolvent_uniform
